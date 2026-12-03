import Mathlib

/-!
# Sorted subtraction and the digit-count dynamics of the Kaprekar map

Lists of signed digits are written least significant first. An ascending list
therefore represents the descending rearrangement of a number when read on paper.
-/
namespace KaprekarDigits

def value (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + B * value B xs

@[simp] theorem value_nil (B : ℤ) : value B [] = 0 := rfl
@[simp] theorem value_cons (B x : ℤ) (xs : List ℤ) :
    value B (x :: xs) = x + B * value B xs := rfl

theorem value_append (B : ℤ) (x y : List ℤ) :
    value B (x ++ y) = value B x + B ^ x.length * value B y := by
  induction x with
  | nil => simp
  | cons a l ih => simp [ih, pow_succ]; ring

theorem ofDigits_eq_value (B : ℕ) (l : List ℕ) :
    ((Nat.ofDigits B l : ℕ) : ℤ) = value B (l.map fun (i : ℕ) => (i : ℤ)) := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a l ih => simp [Nat.ofDigits, ih]

/-- Strip a pair of distinct extremal digits until the middle is constant. -/
inductive Peel : List ℤ → List ℤ → ℕ → Prop
  | flat (a : ℤ) (n : ℕ) : Peel (List.replicate n a) [] n
  | wrap {w p : List ℤ} {n : ℕ} (a b : ℤ) (lt : a < b) (core : Peel w p n) :
      Peel (a :: (w ++ [b])) ((b-a) :: p) n

theorem peel_sorted (w : List ℤ) (ord : w.Pairwise (· ≤ ·)) :
    ∃ p n, Peel w p n := by
  induction w using List.bidirectionalRecOn with
  | H0 => exact ⟨[], 0, Peel.flat 0 0⟩
  | H1 a => exact ⟨[], 1, Peel.flat a 1⟩
  | Hn a w b ih =>
    obtain ⟨left,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨mid,_,right⟩ := List.pairwise_append.mp tail
    have ab : a ≤ b := left b (by simp)
    rcases ab.eq_or_lt with he|hlt
    · have equal : (a :: (w ++ [b])) = List.replicate (a :: (w ++ [b])).length a := by
        apply List.eq_replicate_length.mpr
        intro x hx
        simp at hx
        rcases hx with rfl | h | rfl
        · rfl
        · have aa := left x (by simp [h])
          have bb := right x h b (by simp)
          omega
        · exact he.symm
      exact ⟨[],_,equal ▸ Peel.flat a _⟩
    · obtain ⟨p,n,h⟩ := ih mid
      exact ⟨_,n,Peel.wrap a b hlt h⟩

theorem Peel.length_eq {w p n} (h : Peel w p n) : w.length = 2*p.length+n := by
  induction h with
  | flat => simp
  | wrap a b lt h ih => simp [ih]; omega

theorem Peel.within {w p n} (h : Peel w p n) (B : ℤ)
    (hw : ∀ x ∈ w, 0 ≤ x ∧ x < B) : ∀ x ∈ p, 1 ≤ x ∧ x < B := by
  induction h with
  | flat => simp
  | @wrap w p n a b lt core ih =>
    have ha := hw a (by simp)
    have hb := hw b (by simp)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · exact ih (fun y hy => hw y (by simp [hy])) x h

theorem outer_pair (B a b : ℤ) (w : List ℤ) :
    value B (a::(w++[b])) - value B (a::(w++[b])).reverse =
      (b-a)*(B^(w.length+1)-1)+B*(value B w - value B w.reverse) := by
  have rev : (a::(w++[b])).reverse = b::(w.reverse++[a]) := by simp
  rw [rev]
  simp [value_append, pow_succ]
  ring

/-- The signed result before propagating the borrow. -/
theorem Peel.value_diff {w p n} (h : Peel w p n) (B : ℤ) :
    value B w - value B w.reverse = B^(p.length+n)*value B p.reverse - value B p := by
  induction h with
  | flat => simp
  | @wrap w p n a b lt core ih =>
    rw [outer_pair,ih,core.length_eq]
    simp [value_append,pow_add,pow_succ,two_mul]
    ring

theorem nines (B : ℤ) (z : ℕ) : value B (List.replicate z (B-1)) = B^z-1 := by
  induction z with
  | zero => simp
  | succ z ih => simp [List.replicate_succ,ih,pow_succ]; ring

theorem complement (B : ℤ) (p : List ℤ) :
    value B (p.map fun x => B-1-x) = B^p.length-1-value B p := by
  induction p with
  | nil => simp
  | cons x p ih => simp [ih,pow_succ]; ring

/-- For p=a::t and reverse p=b::u, this is the ordinary output digit word. -/
def output (B a b : ℤ) (t u : List ℤ) (z : ℕ) : List ℤ :=
  ((B-a) :: t.map (fun x => B-1-x)) ++ List.replicate z (B-1) ++ ((b-1) :: u)

theorem output_value (B a b : ℤ) (t u : List ℤ) (z : ℕ)
    (hr : (a::t).reverse=b::u) :
    value B (output B a b t u z) =
      B^((a::t).length+z)*value B (a::t).reverse-value B (a::t) := by
  have upper : value B ((b-1)::u) = value B (a::t).reverse - 1 := by
    rw [hr]; simp; ring
  have low : value B ((B-a) :: t.map (fun x => B-1-x)) =
      B^(a::t).length-value B (a::t) := by
    simp [complement,pow_succ]; ring
  simp only [output,value_append,low,upper,nines,List.length_append,
    List.length_replicate,List.length_cons,List.length_map,pow_add]
  ring

theorem ordinary_subtraction {w : List ℤ} {a b : ℤ} {t u : List ℤ} {n : ℕ}
    (B : ℤ) (h : Peel w (a::t) n) (hr : (a::t).reverse=b::u) :
    value B w - value B w.reverse = value B (output B a b t u n) :=
  (h.value_diff B).trans (output_value B a b t u n hr).symm

theorem output_digits {B a b : ℤ} {t u : List ℤ} {n : ℕ}
    (hb : 2 ≤ B) (valid : ∀ x ∈ a::t, 1 ≤ x ∧ x < B) (hr : (a::t).reverse=b::u) :
    ∀ x ∈ output B a b t u n, 0 ≤ x ∧ x < B := by
  have va := valid a (by simp)
  have vu : ∀ x ∈ b::u, 1 ≤ x ∧ x < B := by
    intro x hx
    apply valid
    rw [← hr,List.mem_reverse] at hx
    exact hx
  have vb := vu b (by simp)
  intro x hx
  simp only [output,List.mem_append,List.mem_cons,List.mem_map,List.mem_replicate] at hx
  rcases hx with ((h|⟨d,hd,rfl⟩)|⟨_,h⟩)|(h|hx)
  · omega
  · have hh := valid d (by simp [hd]); omega
  · omega
  · omega
  · have hh := vu x (by simp [hx]); omega

/-- A linear statistic of the output digits, including each individual digit count. -/
theorem output_stat (B a b : ℤ) (t u : List ℤ) (z : ℕ)
    (hr : (a::t).reverse=b::u) (f : ℤ → ℤ) :
    ((output B a b t u z).map f).sum =
      ((a::t).map f).sum + ((a::t).map (fun x => f (B-1-x))).sum +
      z * f (B-1) + f (b-1)-f b + f (B-a)-f (B-1-a) := by
  have perm : f b + (u.map f).sum = f a + (t.map f).sum := by
    calc f b + (u.map f).sum = ((b::u).map f).sum := by simp
         _ = (((a::t).reverse).map f).sum := by rw [hr]
         _ = f a + (t.map f).sum := by simp [List.map_reverse,add_comm]
  simp [output,List.sum_replicate,Function.comp_def]
  omega

/-- Factoring an iteration through its digit counts preserves the least period on cycles. -/
theorem factor_period {α β : Type*} (encode : α → β) (decode : β → α)
    (x : α) {n : ℕ} (hn : 0<n) (hx : (decode ∘ encode)^[n] x=x) :
    Function.minimalPeriod (encode ∘ decode) (encode x) =
    Function.minimalPeriod (decode ∘ encode) x := by
  let F := decode ∘ encode
  let G := encode ∘ decode
  have e : Function.Semiconj encode F G := fun _ => rfl
  have d : Function.Semiconj decode G F := fun _ => rfl
  have back {k : ℕ} (h : G^[k] (encode x)=encode x) : F^[k] x=x := by
    have eq : F^[k] (F x)=F x := by
      change F^[k] (decode (encode x))=decode (encode x)
      rw [← (d.iterate_right k) (encode x),h]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have inv : F^[m] (F x) = x := by simpa [F,Function.iterate_succ_apply] using hx
    calc F^[k] x = F^[k] (F^[m] (F x)) := by rw [inv]
         _ = F^[m] (F^[k] (F x)) := Function.Commute.iterate_iterate_self F k m _
         _ = x := by rw [eq,inv]
  apply Nat.dvd_antisymm
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    change G^[Function.minimalPeriod F x] (encode x)=encode x
    rw [← (e.iterate_right _ ) x,Function.isPeriodicPt_minimalPeriod F x]
  · apply Function.IsPeriodicPt.minimalPeriod_dvd
    apply back
    exact Function.isPeriodicPt_minimalPeriod G (encode x)


theorem value_nonnegative {B : ℤ} (hB : 0 ≤ B) (w : List ℤ)
    (h : ∀ x ∈ w, 0 ≤ x) : 0 ≤ value B w := by
  induction w with
  | nil => simp
  | cons x t ih =>
    exact add_nonneg (h x (by simp)) (mul_nonneg hB (ih (fun y hy => h y (by simp [hy]))))

def sortedDigits (B x : ℕ) : List ℕ :=
  (B.digits x).mergeSort fun a b => decide (a ≤ b)

def step (B x : ℕ) : ℕ :=
  Nat.ofDigits B (sortedDigits B x) - Nat.ofDigits B (sortedDigits B x).reverse

theorem sortedDigits_ordered (B x : ℕ) :
    ((sortedDigits B x).map fun (y : ℕ) => (y : ℤ)).Pairwise (· ≤ ·) := by
  have s := List.pairwise_mergeSort (le:=fun a b : ℕ => decide (a ≤ b))
    (by simp only [decide_eq_true_eq]; omega)
    (by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) (B.digits x)
  simpa [sortedDigits,List.pairwise_map,Function.onFun] using s

/-- Every nonzero actual Kaprekar image has the normalized digit word used by the verifiers. -/
theorem step_digits {B x : ℕ} (hb : 2 ≤ B) :
    step B x=0 ∨ ∃ (a b : ℤ) (t u : List ℤ) (z : ℕ),
      Peel ((sortedDigits B x).map fun (y : ℕ) => (y : ℤ)) (a::t) z ∧
      (a::t).reverse=b::u ∧
      (∀ y ∈ output B a b t u z, 0 ≤ y ∧ y < B) ∧
      (step B x : ℤ)=value B (output B a b t u z) := by
  let s := sortedDigits B x
  let w := s.map fun (y : ℕ) => (y : ℤ)
  obtain ⟨p,z,peel⟩ := peel_sorted w (sortedDigits_ordered B x)
  have aw : ((Nat.ofDigits B s : ℕ) : ℤ)=value B w := ofDigits_eq_value B s
  have ar : ((Nat.ofDigits B s.reverse : ℕ) : ℤ)=value B w.reverse := by
    simpa [w,List.map_reverse] using ofDigits_eq_value B s.reverse
  have valid : ∀ y ∈ w, 0 ≤ y ∧ y < B := by
    intro y hy
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    change d ∈ (B.digits x).mergeSort _ at hd
    have bd := Nat.digits_lt_base (by omega : 1<B) (List.mem_mergeSort.mp hd)
    omega
  cases p with
  | nil =>
    left
    have v := peel.value_diff B
    simp at v
    change Nat.ofDigits B s - Nat.ofDigits B s.reverse = 0
    omega
  | cons a t =>
    cases rev : (a::t).reverse with
    | nil =>
      have hh := congrArg List.length rev
      simp at hh
    | cons b u =>
      right
      have good := output_digits (by exact_mod_cast hb) (peel.within B valid) rev (n:=z)
      have pos := value_nonnegative (by positivity : (0:ℤ)≤B) _ (fun y h => (good y h).1)
      have sub := ordinary_subtraction B peel rev
      refine ⟨a,b,t,u,z,peel,rev,good,?_⟩
      have order : Nat.ofDigits B s.reverse ≤ Nat.ofDigits B s := by omega
      change ((Nat.ofDigits B s - Nat.ofDigits B s.reverse : ℕ) : ℤ) = _
      rw [Nat.cast_sub order,aw,ar,sub]

def side (c d : ℤ) : ℤ := if d < c then -1 else 1

theorem sum_uniform (w : List ℤ) (f : ℤ → ℤ) (v : ℤ)
    (h : ∀ x ∈ w, f x=v) : (w.map f).sum=(w.length:ℤ)*v := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := h a (by simp)
    have rest := ih (fun b hb => h b (by simp [hb]))
    simp [ha,rest]; ring

/-- For a sorted word, the central equal-digit block has size at most the
imbalance across any digit cut. -/
theorem Peel.middle_le_cut {w p z} (h : Peel w p z) (ord : w.Pairwise (· ≤ ·)) (c : ℤ) :
    (z : ℤ) ≤ |(w.map (side c)).sum| := by
  induction h with
  | flat a z =>
    by_cases ac : a<c <;> simp [side,ac]
  | @wrap w p z a b lt core ih =>
    obtain ⟨left,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨inside,_,right⟩ := List.pairwise_append.mp tail
    have size := core.length_eq
    by_cases low : b<c
    · have same : ∀ x ∈ a::(w++[b]), side c x = -1 := by
        intro x hx
        simp at hx
        rcases hx with rfl|h|rfl
        · simp [side,show x<c by omega]
        · have hb := right x h b (by simp)
          simp [side,show x<c by omega]
        · simp [side,low]
      rw [sum_uniform _ _ _ same, mul_neg_one, abs_neg, abs_of_nonneg (by positivity)]
      simp; omega
    · by_cases high : c≤a
      · have same : ∀ x ∈ a::(w++[b]), side c x = 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl|h
          · simp [side,show ¬x<c by omega]
          · have aa := left x h
            simp [side,show ¬x<c by omega]
        rw [sum_uniform _ _ _ same, mul_one, abs_of_nonneg (by positivity)]
        simp; omega
      · have mid := ih inside
        simpa [side,low,show a<c by omega,add_assoc] using mid

theorem side_reflection (x : ℤ) : side 5 x + side 5 (9-x)=0 := by
  unfold side; split_ifs <;> omega

theorem reflected_sum (p : List ℤ) :
    (p.map (side 5)).sum + (p.map (fun x => side 5 (9-x))).sum=0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    simp only [List.map_cons,List.sum_cons]
    have h := side_reflection a
    omega

theorem output_imbalance (a b : ℤ) (t u : List ℤ) (z : ℕ) (hr : (a::t).reverse=b::u) :
    ((output 10 a b t u z).map (side 5)).sum =
      (z : ℤ) - (if b=5 then 2 else 0) + (if a=5 then 2 else 0) := by
  rw [output_stat _ _ _ _ _ _ hr]
  have hs := reflected_sum (a::t)
  change (List.map (side 5) (a::t)).sum + (List.map (fun x => side 5 (9-x)) (a::t)).sum +
    (z:ℤ)*side 5 9 + side 5 (b-1)-side 5 b+side 5 (10-a)-side 5 (9-a) = _
  rw [hs]; norm_num [side]
  split_ifs <;> omega

/-- Every strict increase of the central block has size two. The two listed
extremal pairs are the only possibilities on such a transition. -/
theorem middle_increase {z next : ℕ} {a b : ℤ} (ord : b ≤ a)
    (bound : (next : ℤ) ≤ |(z:ℤ) - (if b=5 then 2 else 0) + (if a=5 then 2 else 0)|)
    (parity : next%2=z%2) :
    next ≤ z+2 ∧ (z<next → next=z+2 ∧ ((a=5 ∧ b<5) ∨ (b=5 ∧ 5<a ∧ z=0))) := by
  rw [abs_eq_max_neg] at bound
  split_ifs at bound <;> rcases le_max_iff.mp bound with h|h <;> omega


/-- Apply the central-block bound to consecutive ordinary sorted subtractions. -/
theorem middle_transition {a b : ℤ} {t u next p : List ℤ} {z z' : ℕ}
    (rev : (a::t).reverse=b::u) (ab : b≤a)
    (same : next.Perm (output 10 a b t u z)) (sorted : next.Pairwise (·≤·))
    (hp : Peel next p z') :
    z' ≤ z+2 ∧ (z<z' → z'=z+2 ∧ ((a=5 ∧ b<5) ∨ (b=5 ∧ 5<a ∧ z=0))) := by
  apply middle_increase ab
  · have cut := hp.middle_le_cut sorted 5
    rw [(same.map (side 5)).sum_eq,output_imbalance a b t u z rev] at cut
    exact cut
  · have lengths := same.length_eq
    have middle := hp.length_eq
    have sizes := congrArg List.length rev
    simp at sizes
    simp [output] at lengths
    omega
end KaprekarDigits
