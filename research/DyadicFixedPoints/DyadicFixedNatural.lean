import DyadicFixedCounts
import OddFixedConsequences

/-! Unrestricted ordinary fixed points and their digit counts in every odd base. -/
namespace DyadicFixedNatural
open KaprekarDigits LiftCore LiftBags OddFixedPairs OddFixedFrame OddFixedConsequences

def count (B n j : ℕ) := (hist B n).count (j:ℤ)
def excess (B n : ℕ) := count B n B-count B n 0

theorem rules {m n : ℕ} (hm : 0 < m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n) :
    DyadicFixedTree.Rules m (excess (2*m) n) (count (2*m) n) := by
  let B := 2*m
  let h := hist B n
  let s := h.count 0
  let x : Bag := h-s • {0}-s • {(B:ℤ)}
  have db : (B:ℤ)=2*(m:ℤ) := by simp [B]
  have hb : 2 ≤ B := by dsimp [B]; omega
  have cover : s ≤ h.count (B:ℤ) := reg.2.le
  have miss : (B:ℤ)≠0 := by omega
  have zero : x.count 0=0 := by simp [x,s,Multiset.count_sub,Multiset.count_nsmul,Ne.symm miss]
  have top : x.count (B:ℤ)=h.count (B:ℤ)-s := by simp [x,Multiset.count_sub,Multiset.count_nsmul,show B≠0 by omega]
  have inner {j : ℤ} (j0 : j≠0) (jB : j≠B) : x.count j=h.count j := by simp [x,Multiset.count_sub,j0,jB]
  have bounds : bounded B (asc x) := by
    intro j hj
    have pos := Multiset.count_pos.mpr ((Multiset.mem_sort _).mp hj)
    have src : 0 < h.count j := by
      change 0 < x.count j at pos
      simp only [x,Multiset.count_sub] at pos
      omega
    have orig : j∈KaprekarNatural.digits (B+1) n := Multiset.count_pos.mp src
    have lim := KaprekarNatural.valid_digits (b:=B+1) (by omega) n j orig
    by_cases z : j=0
    · subst j; omega
    · omega
  have frame : h=s • {0}+x+s • {(B:ℤ)} := by
    apply Multiset.ext.mpr
    intro j
    by_cases z : j=0
    · subst j; simp [Multiset.count_nsmul,Ne.symm miss,zero,s]
    · by_cases t : j=(B:ℤ)
      · subst j; simp [Multiset.count_nsmul,show B≠0 by omega,top]; omega
      · simp [z,t,inner z t]
  have hs : 0 < s := reg.1 0 (by omega) (by omega)
  have fx := (NineFixedCore.necessary (B:=B) hb hs bounds frame fix).2.1
  rw [db] at bounds fx top
  have central : x.count (m:ℤ)=count B n m := inner (by omega) (by omega)
  have mp : 0 < x.count (m:ℤ) := by rw [central]; exact reg.1 _ (by omega) (by omega)
  have e : x.count (2*(m:ℤ))=excess B n := top
  obtain ⟨a,small,shape⟩ := OddFixedStructure.halves_of_fixed (m:=(m:ℤ)) (by omega) bounds fx
  have mid := OddFixedStructure.middle_count (m:=(m:ℤ)) (by omega) bounds fx mp
  rw [mid,e] at shape
  have hf : advance (2*(m:ℤ)) (halves m a (2*(excess B n)) (excess B n))=halves m a (2*(excess B n)) (excess B n) :=
    (congrArg (advance (2*(m:ℤ))) shape.symm).trans (fx.trans shape)
  apply DyadicFixedCounts.rules hm small hf
  · intro j jp jb
    calc
      count (2*m) n j = x.count (j:ℤ) := (inner (by omega) (by omega)).symm
      _ = _ := congrArg (Multiset.count (j:ℤ)) shape
  · intro j jp jb
    exact reg.1 _ (by omega) (by omega)

theorem excessive_digit {m n j r : ℕ} (hm : 0 < m) (reg : regular (2*m) n) (fix : step (2*m+1) n=n)
    (div : 2^r ∣ 2*m) (jp : 0 < j) (jb : j < 2*m) (large : 2*excess (2*m) n < count (2*m) n j) :
    2^r ∣ j := DyadicFixedTree.divisor_of_over (rules hm reg fix) r div jp jb large

theorem subgroup_digit {v t n j : ℕ} (odd : Odd t) (reg : regular (2*(2^v*t)) n)
    (fix : step (2*(2^v*t)+1) n=n) (jp : 0 < j) (jb : j < 2*2^v) :
    count (2*(2^v*t)) n (j*t)=2*excess (2*(2^v*t)) n := by
  have tp : 0 < t := by obtain ⟨q,hq⟩ := odd; omega
  exact DyadicFixedTree.subgroup v odd (rules (Nat.mul_pos (by positivity) tp) reg fix) jp jb

theorem dyadic_digit {v n j : ℕ} (reg : regular (2^(v+1)) n) (fix : step (2^(v+1)+1) n=n)
    (jp : 0 < j) (jb : j < 2^(v+1)) : count (2^(v+1)) n j=2*excess (2^(v+1)) n := by
  rw [pow_succ'] at reg fix jb ⊢
  exact DyadicFixedTree.uniform v (rules (by positivity) reg fix) jp jb

end DyadicFixedNatural
