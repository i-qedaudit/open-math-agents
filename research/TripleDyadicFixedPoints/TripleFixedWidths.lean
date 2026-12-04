import TripleFixedPrimitive

/-! Exact width spectrum for primitive proper fixed integers. -/
namespace TripleFixedWidths
open KaprekarDigits LiftRegular TripleFixedCoverage TripleFixedFamily TripleFixedPrimitive

def admissible (d w : ℕ) := ∃ c u : ℕ, 0 < c ∧ Nat.Coprime c u ∧ w=2+d*c+2*u

def progression (d w : ℕ) := (∃ k : ℕ, w=d+2+2*k) ∨
    (∃ k : ℕ, w=2*d+4+4*k) ∨ ∃ k : ℕ, w=4*d+4+4*k

theorem coprime_widths (d w : ℕ) : admissible d w ↔ progression d w := by
  constructor
  · rintro ⟨c,u,hc,cop,rfl⟩
    by_cases co : c%2=1
    · left
      let h := c/2
      have eq : c=2*h+1 := by dsimp [h]; omega
      refine ⟨d*h+u,?_⟩
      calc
        2+d*c+2*u=2+d*(2*h+1)+2*u := by rw [← eq]
        _=d+2+2*(d*h+u) := by ring
    · right
      have no : ¬ 2 ∣ u := by
        intro div
        have two := Nat.dvd_gcd (show 2 ∣ c by omega) div
        rw [cop.gcd_eq_one] at two
        omega
      let t := u/2
      have ue : u=2*t+1 := by dsimp [t]; omega
      by_cases cm : c%4=2
      · left
        let h := c/4
        have eq : c=4*h+2 := by dsimp [h]; omega
        refine ⟨d*h+t,?_⟩
        calc
          2+d*c+2*u=2+d*(4*h+2)+2*(2*t+1) := by rw [← eq,← ue]
          _=2*d+4+4*(d*h+t) := by ring
      · right
        let h := c/4-1
        have eq : c=4*h+4 := by dsimp [h]; omega
        refine ⟨d*h+t,?_⟩
        calc
          2+d*c+2*u=2+d*(4*h+4)+2*(2*t+1) := by rw [← eq,← ue]
          _=4*d+4+4*(d*h+t) := by ring
  · rintro (⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩)
    · exact ⟨1,k,by decide,Nat.coprime_one_left _,by ring⟩
    · have cop : Nat.Coprime 2 (2*k+1) := Nat.coprime_two_left.mpr ⟨k,rfl⟩
      exact ⟨2,2*k+1,by decide,cop,by ring⟩
    · have cop : Nat.Coprime 2 (2*k+1) := Nat.coprime_two_left.mpr ⟨k,rfl⟩
      exact ⟨4,2*k+1,by decide,cop.pow_left 2,by ring⟩

theorem spectrum (v w : ℕ) :
    (∃ n : ℕ, primitiveProper (top v+1) n ∧ step (top v+1) n=n ∧
      (Nat.digits (top v+1) n).length=w) ↔
    (∃ k : ℕ, w=2*top v-1+2*k) ∨ (∃ k : ℕ, w=4*top v-2+4*k) ∨
      ∃ k : ℕ, w=8*top v-8+4*k := by
  let d := 2*top v-3
  have form : (∃ n : ℕ, primitiveProper (top v+1) n ∧ step (top v+1) n=n ∧
      (Nat.digits (top v+1) n).length=w) ↔ admissible d w := by
    constructor
    · rintro ⟨n,prim,fix,size⟩
      obtain ⟨c,u,hc,cop,rfl⟩ := (primitive_points v n).mp ⟨prim,fix⟩
      refine ⟨c,u,hc,cop,?_⟩
      simpa [d,mul_comm] using size.symm.trans (width v (by decide : 0 < 1) hc u)
    · rintro ⟨c,u,hc,cop,rfl⟩
      obtain ⟨prim,fix⟩ := (primitive_points v _).mpr ⟨c,u,hc,cop,rfl⟩
      exact ⟨value v 1 c u,prim,fix,by simpa [d,mul_comm] using width v (by decide : 0 < 1) hc u⟩
  have low : 2 ≤ top v := by
    have p : 0 < 2^(v+1) := by positivity
    change 2 ≤ 2^(v+1)*3
    omega
  rw [form,coprime_widths]
  unfold progression
  rw [show d+2=2*top v-1 by dsimp [d]; omega,
    show 2*d+4=4*top v-2 by dsimp [d]; omega,
    show 4*d+4=8*top v-8 by dsimp [d]; omega]

end TripleFixedWidths
