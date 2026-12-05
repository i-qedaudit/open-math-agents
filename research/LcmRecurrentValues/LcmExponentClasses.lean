import LcmPowerSteps

namespace LcmValues

open Filter

/-- Exponents a+1, a+h+1, a+2h+1, ... . -/
def exponentClass (a h e : ℕ) : Prop := ∃ j, e = a+j*h+1

def tailImpl (P Q : ℕ → Prop) : Prop := ∀ᶠ n : ℕ in atTop, P n → Q n

theorem exponentClass_iff (a h e : ℕ) :
    exponentClass a h e ↔ a+1 ≤ e ∧ e ≡ a+1 [MOD h] := by
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨by omega,?_⟩
    rw [show a+j*h+1=h*j+(a+1) by ring]
    exact Nat.ModEq.modulus_mul_add
  · rintro ⟨le,mod⟩
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add le).mp mod.symm
    exact ⟨j,by rw [hj]; ring⟩

theorem exponent_tail {a b h g : ℕ} (hh : 0 < h) :
    tailImpl (exponentClass a h) (exponentClass b g) ↔ g ∣ h ∧ a ≡ b [MOD g] := by
  constructor
  · intro inc
    obtain ⟨N,hN⟩ := eventually_atTop.mp inc
    let t := a+N*h+1
    have above : N ≤ t := by have := Nat.le_mul_of_pos_right N hh; dsimp [t]; omega
    have old : exponentClass a h t := ⟨N,rfl⟩
    have next : exponentClass a h (t+h) := ⟨N+1,by dsimp [t]; ring⟩
    have left := ((exponentClass_iff b g t).mp (hN t above old)).2
    have right := ((exponentClass_iff b g (t+h)).mp (hN (t+h) (by omega) next)).2
    have step : g ∣ h := by
      have sub := (Nat.modEq_iff_dvd' (show t ≤ t+h by omega)).mp (left.trans right.symm)
      simpa using sub
    have other := (((exponentClass_iff a h t).mp old).2.of_dvd step).symm.trans left
    exact ⟨step,Nat.ModEq.add_right_cancel' 1 other⟩
  · rintro ⟨step,res⟩
    apply eventually_atTop.mpr
    refine ⟨b+1,?_⟩
    intro n hn hit
    have cls := ((exponentClass_iff a h n).mp hit).2.of_dvd step
    exact (exponentClass_iff b g n).mpr ⟨hn,cls.trans (res.add_right 1)⟩

theorem exponent_compatible {a b h g : ℕ} (hh : 0 < h) (hg : 0 < g) :
    (∀ B, ∃ e, B < e ∧ exponentClass a h e ∧ exponentClass b g e) ↔
      a ≡ b [MOD Nat.gcd h g] := by
  constructor
  · intro all
    obtain ⟨e,_,e1,e2⟩ := all 0
    have left := ((exponentClass_iff a h e).mp e1).2.of_dvd (Nat.gcd_dvd_left h g)
    have right := ((exponentClass_iff b g e).mp e2).2.of_dvd (Nat.gcd_dvd_right h g)
    exact Nat.ModEq.add_right_cancel' 1 (left.symm.trans right)
  · intro res B
    let y := Nat.chineseRemainder' (res.add_right 1)
    let t := B+a+b+2
    let e := (h*g)*t+(y:ℕ)
    have big : t ≤ e := by
      have := Nat.le_mul_of_pos_left t (Nat.mul_pos hh hg)
      dsimp only [e]; omega
    have congr : e ≡ (y:ℕ) [MOD h*g] := Nat.ModEq.modulus_mul_add
    have mh := (congr.of_dvd (dvd_mul_right h g)).trans y.property.1
    have mg := (congr.of_dvd (dvd_mul_left g h)).trans y.property.2
    refine ⟨e,by dsimp [t] at big; omega,(exponentClass_iff _ _ _).mpr ⟨?_,mh⟩,
      (exponentClass_iff _ _ _).mpr ⟨?_,mg⟩⟩ <;> dsimp [t] at big <;> omega

theorem on_power_iff {K u p e : ℕ} (hu : 0 < u) (hp : p.Prime) (onK : p ∣ K) (he : 0 < e) :
    p ∣ quot K u (p^e) ↔ exponentClass (u.factorization p) ((K+p).factorization p) e := by
  have h : 2 ≤ p^e := one_lt_pow₀ hp.one_lt he.ne'
  rw [forced_iff hu hp onK h]
  constructor
  · rintro ⟨j,eq⟩
    exact ⟨j,(pow_right_injective₀ hp.pos hp.ne_one) eq⟩
  · rintro ⟨j,eq⟩
    exact ⟨j,congrArg (fun v : ℕ => p^v) eq⟩

theorem not_tail_iff (P Q : ℕ → Prop) :
    ¬tailImpl P Q ↔ {n : ℕ | 2 ≤ n ∧ P n ∧ ¬ Q n}.Infinite := by
  rw [tailImpl, eventually_atTop, Set.infinite_iff_exists_gt]
  push Not
  constructor
  · intro h B
    obtain ⟨n,hn,yes,no⟩ := h (B+2)
    exact ⟨n,⟨by omega,yes,no⟩,by omega⟩
  · intro h B
    obtain ⟨n,hn,big⟩ := h B
    exact ⟨n,big.le,hn.2.1,hn.2.2⟩

end LcmValues
