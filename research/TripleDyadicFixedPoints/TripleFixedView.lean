import DyadicFixedNatural
import TripleFixedBand

/-! The lower digit counts and their two increasing rows, read from an arbitrary regular fixed integer. -/
namespace TripleFixedView
open KaprekarDigits LiftCore LiftBags OddFixedPairs OddCutRows OddFixedFrame
open OddFixedConsequences DyadicFixedNatural

theorem core {m n : ℕ} (hm : 0 < m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n) :
    let B := 2*m
    let c := excess B n
    ∃ a : Bag, (∀ j∈a, 1 ≤ j ∧ j < (m:ℤ)) ∧
      advance (2*(m:ℤ)) (halves m a (2*c) c)=halves m a (2*c) c ∧
      ∀ j : ℕ, 0 < j → j < B → count B n j=(halves m a (2*c) c).count (j:ℤ) := by
  let B := 2*m
  let h := hist B n
  let s := h.count 0
  let c := excess B n
  let x := h.filter (fun d : ℤ => 1 ≤ d ∧ d < B)+c • {(B:ℤ)}
  have bp : 2 ≤ B := by dsimp [B]; omega
  have castB : (B:ℤ)=2*(m:ℤ) := by simp [B]
  have top : h.count (B:ℤ)=s+c := by
    have lt := reg.2
    change s < h.count (B:ℤ) at lt
    change h.count (B:ℤ)=s+(h.count (B:ℤ)-s)
    omega
  have valid : bounded B (asc x) := by
    intro d hd
    rcases Multiset.mem_add.mp ((Multiset.mem_sort _).mp hd) with a|b
    · have lim := (Multiset.mem_filter.mp a).2
      exact ⟨lim.1,lim.2.le⟩
    · have eq := Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp b).2
      omega
  have frame : h=s • {0}+x+s • {(B:ℤ)} := by
    apply Multiset.ext.mpr
    intro d
    simp only [x,Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,Multiset.count_filter]
    by_cases z : d=0
    · subst d; simp [s,show (0:ℤ)≠(B:ℤ) by omega]
    · by_cases high : d=(B:ℤ)
      · subst d; simp [top,show B≠0 by omega,Nat.add_comm]
      · by_cases lim : 1 ≤ d ∧ d < B
        · simp [z,high,lim]
        · have missing : d∉h := by
            intro hit
            have b := KaprekarNatural.valid_digits (b:=B+1) (by omega) n d hit
            omega
          simp [z,high,lim,Multiset.count_eq_zero_of_notMem missing]
  have inner (j : ℤ) (lo : 0 < j) (hi : j < B) : x.count j=h.count j := by
    simp [x,show 1 ≤ j ∧ j < B by omega,show j≠(B:ℤ) by omega]
  have xc : x.count (2*(m:ℤ))=c := by
    rw [←castB]
    simp [x,Multiset.count_nsmul]
  have hs : 0 < s := reg.1 0 (by omega) (by omega)
  have fx := (NineFixedCore.necessary (B:=B) bp hs valid frame fix).2.1
  rw [castB] at fx valid
  have mp : 0 < x.count (m:ℤ) := by
    rw [inner _ (by omega) (by dsimp [B]; omega)]
    exact reg.1 _ (by omega) (by omega)
  obtain ⟨a,small,shape⟩ := OddFixedStructure.halves_of_fixed (m:=(m:ℤ)) (by omega) valid fx
  have middle := OddFixedStructure.middle_count (m:=(m:ℤ)) (by omega) valid fx mp
  rw [middle,xc] at shape
  refine ⟨a,small,(congrArg (advance (2*(m:ℤ))) shape.symm).trans (fx.trans shape),?_⟩
  intro j jp jb
  exact (inner _ (by omega) (by omega)).symm.trans (congrArg (Multiset.count (j:ℤ)) shape)

theorem rows {m n : ℕ} (hm : 0 < m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n) :
    let B := 2*m
    let c := excess B n
    let k := count B n
    ∃ a : Bag, (∀ d∈a, 1 ≤ d ∧ d < (m:ℤ)) ∧
      (∀ i, 0 < i → i < m → k i=a.count (i:ℤ)) ∧
      ∀ j, 0 < j → j < B → k j=(sums m a c).count (j:ℤ)+(sums m a c).count ((B:ℤ)-j) := by
  obtain ⟨a,small,hf,agree⟩ := core hm reg fix
  refine ⟨a,small,?_,?_⟩
  · intro i ip ib
    have absent : a.count (2*(m:ℤ)-i)=0 := Multiset.count_eq_zero_of_notMem (fun hit => by
      have := (small _ hit).2; omega)
    rw [agree i ip (by omega)]
    simp [halves,DyadicFixedCounts.reflected,show (i:ℤ)≠(m:ℤ) by omega,show (i:ℤ)≠2*(m:ℤ) by omega,absent]
  · intro j jp jb
    have eq := congrArg (Multiset.count (j:ℤ)) (hf.symm.trans (core_step (by omega) small _))
    simp only [Multiset.count_add,DyadicFixedCounts.reflected] at eq
    rw [agree j jp jb]
    simpa [Multiset.count_nsmul,show (j:ℤ)≠2*(m:ℤ) by omega,Multiset.coe_count] using eq

theorem symmetric {m n : ℕ} (hm : 0 < m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n) {j : ℕ}
    (jp : 0 < j) (jb : j < 2*m) : count (2*m) n (2*m-j)=count (2*m) n j := by
  obtain ⟨_,_,_,fold⟩ := rows hm reg fix
  rw [fold j jp jb,fold (2*m-j) (by omega) (by omega),Nat.cast_sub jb.le,sub_sub_cancel]
  exact Nat.add_comm ..

end TripleFixedView
