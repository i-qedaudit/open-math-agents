import NineFixedShape

/-! Regular histograms of ordinary base-nine integers and their fixed-point representatives. -/
namespace NineFixedNumbers
open KaprekarDigits KaprekarWidth LiftCore LiftBags LiftRegular NinePairs NineTable

abbrev histogram (n : ℕ) : Bag := bag (KaprekarNatural.digits 9 n)

/-- Definition 3: every digit occurs and eights outnumber zeros. -/
def regular (n : ℕ) := (∀ j : Fin 9, 0 < (histogram n).count (j.val:ℤ)) ∧
  (histogram n).count 0 < (histogram n).count 8

def core (c : ℕ) := profile (2*c) (2*c) (2*c) (2*c) c
def full (s c : ℕ) : Bag := s • {0}+core c+s • {8}
def word (s : ℕ) (x : Bag) := fixed 9 (frame 8 s (asc x))
def number (s : ℕ) (x : Bag) := Nat.ofDigits 9 ((word s x).map Int.toNat)

theorem split_regular {n : ℕ} (reg : regular n) :
    ∃ (s : ℕ) (x : Bag), 0 < s ∧ bounded 8 (asc x) ∧
      (∀ j : ℕ, 0 < j → j≤8 → 0 < x.count (j:ℤ)) ∧ histogram n=s • {0}+x+s • {8} := by
  let h := histogram n
  let s := h.count 0
  let x : Bag := h-s • {0}-s • {8}
  have hs : 0 < s := reg.1 ⟨0,by decide⟩
  have hi : s<h.count 8 := reg.2
  have zero : x.count 0=0 := by simp [x,s,Multiset.count_sub,Multiset.count_nsmul]
  have top : x.count 8=h.count 8-s := by simp [x,Multiset.count_sub,Multiset.count_nsmul]
  have inside {j : ℤ} (j0 : j≠0) (j8 : j≠8) : x.count j=h.count j := by
    simp [x,Multiset.count_sub,j0,j8]
  refine ⟨s,x,hs,?_,?_,?_⟩
  · intro j hj
    have pos := Multiset.count_pos.mpr ((Multiset.mem_sort _).mp hj)
    have base : 0 < h.count j := by
      change 0 < x.count j at pos
      simp only [x,Multiset.count_sub] at pos
      omega
    have orig : j ∈ KaprekarNatural.digits 9 n := Multiset.count_pos.mp base
    have bound := KaprekarNatural.valid_digits (b:=9) (by decide) n j orig
    by_cases z : j=0
    · subst j; omega
    · omega
  · intro j lower upper
    by_cases e : j=8
    · subst j; exact top ▸ (by omega)
    · rw [inside (by omega) (by omega)]
      exact reg.1 ⟨j,by omega⟩
  · change h=_
    apply Multiset.ext.mpr
    intro j
    by_cases z : j=0
    · subst j; simp [Multiset.count_nsmul,zero,s]
    · by_cases e : j=8
      · subst j; simp [Multiset.count_nsmul,top]; omega
      · simp [z,e,inside z e]

theorem core_count (c : ℕ) (j : ℤ) :
    (core c).count j=if j=8 then c else if 1≤j ∧ j<8 then 2*c else 0 := by
  by_cases ok : 1≤j ∧ j≤8
  · obtain ⟨l,h⟩ := ok
    interval_cases j <;> simp [core,profile,Multiset.count_nsmul]
  · have neq : j≠1 ∧ j≠2 ∧ j≠3 ∧ j≠4 ∧ j≠5 ∧ j≠6 ∧ j≠7 ∧ j≠8 := by omega
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := neq
    simp [core,profile,h1,h2,h3,h4,h5,h6,h7,h8,show ¬(1≤j ∧ j<8) by omega]

private def regularBands (c : ℕ) : List Band :=
  [⟨1,8,c⟩,⟨1,7,c⟩,⟨2,7,c⟩,⟨2,6,c⟩,⟨3,6,c⟩,⟨3,5,c⟩,⟨4,5,c⟩]

theorem core_fixed {c : ℕ} (hc : 0 < c) : ready 8 (core c) ∧ advance 8 (core c)=core c := by
  apply transition (regularBands c) 4 c
  · norm_num [regularBands,nested]
  · simp [regularBands,gaps]; omega
  all_goals
    apply Multiset.ext.mpr
    intro d
    have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ (d≠1 ∧ d≠2 ∧ d≠3 ∧ d≠4 ∧ d≠5 ∧ d≠6 ∧ d≠7 ∧ d≠8) := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ <;>
      norm_num [regularBands,input,result,counts,inPair,outPair,core,profile,Multiset.count_nsmul,
        Multiset.count_singleton, *] <;> omega

theorem digits_inj {n m : ℕ} (eq : KaprekarNatural.digits 9 n=KaprekarNatural.digits 9 m) : n=m := by
  have e := congrArg (List.map Int.toNat) eq
  simpa [KaprekarNatural.digits,List.map_map,Function.comp_def] using e

theorem realize {s : ℕ} {x : Bag} (hs : 0 < s) (hx : ready 8 x) (fix : advance 8 x=x) :
    KaprekarNatural.digits 9 (number s x)=word s x ∧
      histogram (number s x)=s • {0}+x+s • {8} ∧ step 9 (number s x)=number s x := by
  let v := frame 8 s (asc x)
  let w := word s x
  have ord := frame_order (B:=8) (by decide) s hx.1 (asc_order x)
  obtain ⟨perm,tail,last⟩ := subtraction (B:=8) (by decide) hs hx.1 (asc_order x) hx.2
  change w=tail++[8] at last
  have vw : valid 9 w := fixed_valid (by decide) v
  have bound : ∀ d∈w.map Int.toNat, d<9 := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have := vw a ha
    omega
  have top : ∀ ne : w.map Int.toNat≠[], (w.map Int.toNat).getLast ne≠0 := by simp [last]
  have dw : KaprekarNatural.digits 9 (number s x)=w := by
    change (((Nat.digits 9 (Nat.ofDigits 9 (w.map Int.toNat))).map fun d : ℕ => (d:ℤ)))=w
    rw [Nat.digits_ofDigits _ (by decide) _ bound top,List.map_map]
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left (fun d hd => Int.toNat_of_nonneg (vw d hd).1)
  have corePerm : (reduced 8 (asc x)).Perm (asc x) :=
    Multiset.coe_eq_coe.mp (fix.trans (bag_asc x).symm)
  have p : w.Perm v := perm.trans ((corePerm.append_left _).append_right _)
  have sortedW : sorted w=v := ((List.perm_insertionSort _ w).trans p).eq_of_pairwise' (List.pairwise_insertionSort ..) ord
  have sortedV : sorted v=v := ord.insertionSort_eq
  refine ⟨dw,?_,?_⟩
  · have hist := Multiset.coe_eq_coe.mpr p
    change bag w=bag (frame 8 s (asc x)) at hist
    rw [frame,bag_append,bag_append,bag_replicate,bag_replicate,bag_asc] at hist
    change bag (KaprekarNatural.digits 9 (number s x))=_
    rwa [dw]
  · apply digits_inj
    rw [KaprekarNatural.natural_step (by decide),dw,ordinary]
    have eq : fixed 9 w=w := by
      change fixed 9 w=fixed 9 v
      simp only [fixed,sortedW,sortedV,p.length_eq]
    change trim (fixed 9 w)=w
    rw [eq,last]
    simp [trim]

end NineFixedNumbers
