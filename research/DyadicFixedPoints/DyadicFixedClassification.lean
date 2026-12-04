import DyadicFixedNatural

/-! Classification by the zero and maximum counts, and the digit width of every member. -/
namespace DyadicFixedClassification
open KaprekarDigits LiftBags OddFixedFrame OddFixedConsequences DyadicFixedNatural

def point (v s c : ℕ) := OddFixedClassification.integer (2^(v+1)) 1 s c 0
def index (B s c n : ℕ) := regular B n ∧ count B n 0=s ∧ count B n B=s+c

theorem member (v : ℕ) {s c : ℕ} (hs : 0 < s) (hc : 0 < c) :
    let B := 2^(v+1)
    countsAtLeast B s c (point v s c) ∧ step (B+1) (point v s c)=point v s c := by
  simpa only [Nat.mul_one,point] using (OddFixedClassification.realize_parameter (by decide : 0<1)
    (by decide : Odd 1) hs hc (zero_allowed (2^(v+1)) 1)).2

theorem indexed {B s c n : ℕ} (hs : 0 < s) (hc : 0 < c) (k : countsAtLeast B s c n) :
    index B s c n := by
  refine ⟨⟨?_,by rw [k.1,k.2.1]; omega⟩,by simpa [count] using k.1,k.2.1⟩
  intro j jl jb
  by_cases z : j=0
  · simpa only [z,k.1] using hs
  · by_cases h : j=(B:ℤ)
    · rw [h,k.2.1]; omega
    · exact lt_of_lt_of_le hc (k.2.2 _ (by omega) (by omega))

theorem classify (v : ℕ) {s c n : ℕ} (hs : 0 < s) (hc : 0 < c) :
    let B := 2^(v+1)
    (index B s c n ∧ step (B+1) n=n) ↔ n=point v s c := by
  let B := 2^(v+1)
  have data := member v hs hc
  constructor
  · rintro ⟨⟨regular,zeros,tops⟩,fix⟩
    have ex : excess B n=c := by unfold excess; rw [tops,zeros]; omega
    have k : countsAtLeast B s c n := by
      refine ⟨by simpa [count] using zeros,tops,?_⟩
      intro j jp jb
      have defj : (j.toNat:ℤ)=j := Int.toNat_of_nonneg (by omega)
      have eq := dyadic_digit (j:=j.toNat) regular fix (by omega) (by change j.toNat < B; omega)
      change count B n j.toNat=2*excess B n at eq
      rw [ex,count,defj] at eq
      omega
    obtain ⟨p,_,unique⟩ := dyadic_unique v hs hc
    exact (unique n ⟨k,fix⟩).trans (unique (point v s c) data).symm
  · rintro rfl
    exact ⟨indexed hs hc data.1,data.2⟩

theorem unique (v : ℕ) {s c : ℕ} (hs : 0 < s) (hc : 0 < c) :
    let B := 2^(v+1)
    ∃! n : ℕ, index B s c n ∧ step (B+1) n=n :=
  ⟨point v s c,(classify v hs hc).mpr rfl,fun _ h => (classify v hs hc).mp h⟩

theorem width (v : ℕ) {s c : ℕ} (hs : 0 < s) (hc : 0 < c) :
    let B := 2^(v+1)
    (Nat.digits (B+1) (point v s c)).length=2*s+c*(2*B-1) := by
  simpa [point] using OddFixedClassification.width (by decide : 0<1) (by decide : Odd 1) hs hc
    (zero_allowed (2^(v+1)) 1)

end DyadicFixedClassification
