import NestedKaprekarBands
import KaprekarNatural

/-! A fixed point satisfies one exact linear balance for every digit statistic. -/
namespace KaprekarFixedBalance
open KaprekarDigits KaprekarWidth KaprekarNatural NinePairs NestedKaprekarBands

def gap (e : Edge) : ℤ := e.2-e.1
def largest (es : List Edge) := (es.head?.map gap).getD 0
def smallest (es : List Edge) := (es.getLast?.map gap).getD 0

def loss (B : ℤ) (f : ℤ → ℤ) (e : Edge) : ℤ := f e.1+f e.2-f (gap e)-f (B-gap e)
def correction (B : ℤ) (f : ℤ → ℤ) (es : List Edge) : ℤ :=
  f (smallest es-1)-f (smallest es)+f (B+1-largest es)-f (B-largest es)
def totalLoss (B : ℤ) (f : ℤ → ℤ) (rs : List Band) : ℤ :=
  (rs.map fun r => (r.copies:ℤ)*loss B f (edge r)).sum

theorem heads {rs : List Band} (pos : copiesPositive rs) :
    (gaps rs).head?=((edges rs).head?.map gap) := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    have nc := (pos r (by simp)).ne'
    simp [gaps,List.head?_append,List.head?_replicate,nc,edges,edge,gap]

theorem lasts {rs : List Band} (pos : copiesPositive rs) :
    (gaps rs).getLast?=((edges rs).getLast?.map gap) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have nc := (pos r (by simp)).ne'
    have p : copiesPositive rs := fun v hv => pos v (List.mem_cons_of_mem _ hv)
    rw [gaps,List.getLast?_append,List.getLast?_replicate,if_neg nc,ih p]
    change (((edges rs).getLast?.map gap).or (some (gap (edge r)))) =
      ((([edge r]++edges rs).getLast?).map gap)
    rw [List.getLast?_append,Option.map_or]
    rfl

theorem accounting (B : ℤ) (f : ℤ → ℤ) (m : ℤ) (z : ℕ) (rs : List Band) :
    ((source m z rs).map f).sum - ((gaps rs).map f).sum -
        ((gaps rs).map (fun x => f (B-x))).sum - (z:ℤ)*f B =
      totalLoss B f rs + (z:ℤ)*(f m-f B) := by
  induction rs with
  | nil => simp [source,gaps,totalLoss,List.sum_replicate]; ring
  | cons r rs ih =>
    simp only [source,gaps,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
      nsmul_eq_mul,totalLoss,List.map_cons,List.sum_cons,loss,edge,gap] at ih ⊢
    linear_combination ih

theorem fixed_word {b n : ℕ} (hb : 2≤b) (point : step b n=n) :
    fixed (b:ℤ) (digits b n)=digits b n := by
  let w := digits b n
  have own : w=trim (fixed (b:ℤ) w) := by
    have same := natural_step hb n
    rw [point] at same
    exact same
  have sub : (trim (fixed (b:ℤ) w)).Sublist (fixed (b:ℤ) w) := by
    simpa only [trim,List.reverse_reverse] using
      (List.dropWhile_sublist (l:=(fixed (b:ℤ) w).reverse) (· == (0:ℤ))).reverse
  exact (own.trans (sub.eq_of_length (by rw [← own,fixed_length]))).symm

/-- The end corrections of the positive gaps give the entire inhomogeneous
    part of the fixed-point equations in every base. -/
theorem necessary {b n : ℕ} (hb : 2≤b) (hn : 0<n) (point : step b n=n) :
    ∃ (rs : List Band) (m : ℤ) (z : ℕ), rs≠[] ∧ copiesPositive rs ∧
      chain (midpoint m z) (edges rs) ∧ inside 0 ((b:ℤ)-1) (midpoint m z) (edges rs) ∧
      (digits b n).Perm (source m z rs) ∧
      ∀ f : ℤ → ℤ, totalLoss ((b:ℤ)-1) f rs+(z:ℤ)*(f m-f ((b:ℤ)-1))=
        correction ((b:ℤ)-1) f (edges rs) := by
  let w := digits b n
  have validW := valid_digits hb n
  have fp : fixed (b:ℤ) w=w := fixed_word hb point
  have desc := describe (B:=(b:ℤ)) (by omega) w validW
  generalize fw : fixed (b:ℤ) w = out at desc
  cases desc with
  | flat j k perm =>
    have zeroes : w=List.replicate k 0 := fp.symm.trans fw
    have place := congrArg (fun v : List ℤ => Nat.ofDigits b (v.map Int.toNat)) zeroes
    simp [w,digits,List.map_map,Function.comp_def,Nat.ofDigits_digits] at place
    omega
  | sub s perm ord a d t u z peel rev =>
    have bounds : ∀ e∈s, 0≤e ∧ e≤(b:ℤ)-1 := by
      intro e he
      have h := validW e (perm.mem_iff.mpr he)
      omega
    obtain ⟨rs,m,src,gg,pos,ch,ins⟩ := compress peel ord bounds
    have nonempty : rs≠[] := fun h => by simp [h,gaps] at gg
    have hi : largest (edges rs)=a := by
      unfold largest
      rw [← heads pos,gg]
      rfl
    have lo : smallest (edges rs)=d := by
      unfold smallest
      rw [← lasts pos,gg,List.getLast?_eq_head?_reverse,rev]
      rfl
    refine ⟨rs,m,z,nonempty,pos,ch,ins,src ▸ perm,?_⟩
    intro f
    have st := output_stat (b:ℤ) a d t u z rev f
    have equal : ((source m z rs).map f).sum=((output (b:ℤ) a d t u z).map f).sum := by
      rw [src,← fw,fp]
      exact (perm.symm.map _).sum_eq
    have acc := accounting ((b:ℤ)-1) f m z rs
    rw [gg,equal,st] at acc
    rw [correction,lo,hi,sub_add_cancel]
    linarith only [acc]

end KaprekarFixedBalance
