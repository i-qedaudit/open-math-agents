import OddFixedStructure

/-! The ordinary middle-digit identity only needs zeros, enough maxima, and a middle digit. -/
namespace OddFixedNatural
open KaprekarDigits KaprekarWidth LiftCore LiftBags

abbrev histogram (b n : ℕ) : Bag := bag (KaprekarNatural.digits b n)

theorem middle {m n : ℕ} (hm : 0 < m) (fix : step (2*m+1) n=n)
    (zeros : 0 < (histogram (2*m+1) n).count 0)
    (tops : (histogram (2*m+1) n).count 0 ≤ (histogram (2*m+1) n).count (2*(m:ℤ)))
    (present : 0 < (histogram (2*m+1) n).count (m:ℤ)) :
    (histogram (2*m+1) n).count (m:ℤ) =
      2*((histogram (2*m+1) n).count (2*(m:ℤ))-(histogram (2*m+1) n).count 0) := by
  let B := 2*m
  let h := histogram (B+1) n
  let s := h.count 0
  let x : Bag := h-s • {0}-s • {(B:ℤ)}
  have db : (B:ℤ)=2*(m:ℤ) := by simp [B]
  have hb : 2 ≤ B := by dsimp [B]; omega
  have cover : s ≤ h.count (B:ℤ) := by rw [db]; exact tops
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
  have fx := (NineFixedCore.necessary (B:=B) hb zeros bounds frame fix).2.1
  rw [db] at bounds fx top
  have ordinary := inner (j:=(m:ℤ)) (by omega) (by omega)
  have middlePos : 0 < x.count (m:ℤ) := by rw [ordinary]; exact present
  have center := OddFixedStructure.middle_count (m:=(m:ℤ)) (by omega) bounds fx middlePos
  rwa [ordinary,top] at center

end OddFixedNatural
