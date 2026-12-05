import Mathlib

namespace FibSieve
open Nat

/-- The excluded progression attached to index t uses the preceding Fibonacci number. -/
def hit (t x : ℕ) : Prop := x ≡ fib (t-1) [MOD fib t]

instance (t x : ℕ) : Decidable (hit t x) := inferInstanceAs (Decidable (_ ≡ _ [MOD _]))

def survives (x : ℕ) : Prop := ∀ t, 3 ≤ t → ¬hit t x

def included (a b : ℕ) : Prop := ∀ x, hit b x → hit a x

def period (a : ℕ) : ℕ := if a=3 then 1 else if 2 ∣ a then 2 else 4

def scalar (a : ℕ) : ZMod (fib a) := fib (a+1)

theorem fib_dvd_iff {a b : ℕ} (ha : 3 ≤ a) : fib a ∣ fib b ↔ a ∣ b := by
  constructor
  · intro h
    have eq : fib (Nat.gcd a b) = fib a := by rw [fib_gcd, gcd_eq_left_iff_dvd.mpr h]
    apply gcd_eq_left_iff_dvd.mp
    have le := gcd_le_left b (by omega : 0 < a)
    by_contra ne
    have lt : Nat.gcd a b < a := by omega
    have f : fib (Nat.gcd a b) < fib a := by
      by_cases sm : Nat.gcd a b < 2
      · exact lt_of_le_of_lt (fib_mono (by omega : Nat.gcd a b ≤ 2)) ((fib_lt_fib (by decide : 2 ≤ 2)).mpr (by omega))
      · exact (fib_lt_fib (by omega)).mpr lt
    omega
  · exact fun h => fib_dvd _ _ h

theorem scalar_pred {a : ℕ} (ha : 1 ≤ a) : scalar a = (fib (a-1) : ZMod (fib a)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp [scalar, fib_add_two]

theorem hit_cast {a x : ℕ} (ha : 1 ≤ a) : hit a x ↔ (x : ZMod (fib a)) = scalar a := by
  rw [scalar_pred ha]
  exact (ZMod.natCast_eq_natCast_iff ..).symm

theorem fib_multiple_succ (a q : ℕ) :
    (fib (a*q+1) : ZMod (fib a)) = scalar a ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, fib_add]
    push_cast
    simp only [ZMod.natCast_self, mul_zero, zero_add, ih, pow_succ, scalar]

theorem scalar_square {a : ℕ} (ha : 1 ≤ a) : scalar a ^ 2 = (-1 : ZMod (fib a))^a := by
  have key := Int.fib_succ_mul_fib_pred_sub_fib_sq (a : ℤ)
  have pred : (a : ℤ) - 1 = ((a-1 : ℕ) : ℤ) := by omega
  rw [←Int.natCast_succ, pred, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast,
    Int.natAbs_natCast] at key
  have cast := congrArg (fun z : ℤ => (z : ZMod (fib a))) key
  push_cast at cast
  rw [ZMod.natCast_self] at cast
  change (scalar a) * _ - 0^2 = _ at cast
  rw [←scalar_pred ha] at cast
  simpa [pow_two] using cast

private theorem scalar_ne_one {a : ℕ} (ha : 4 ≤ a) : scalar a ≠ 1 := by
  intro h
  have f : 1 < fib (a-1) := lt_of_le_of_lt (by decide : 1 ≤ fib 2)
    ((fib_lt_fib (by decide : 2 ≤ 2)).mpr (by omega))
  have g : fib (a-1) < fib a := (fib_lt_fib (by omega)).mpr (by omega)
  rw [scalar_pred (by omega)] at h
  have m := (ZMod.natCast_eq_natCast_iff (fib (a-1)) 1 (fib a)).mp (by simpa using h)
  change fib (a-1) % fib a = 1 % fib a at m
  rw [Nat.mod_eq_of_lt g, Nat.mod_eq_of_lt (by omega : 1 < fib a)] at m
  omega

theorem scalar_order {a : ℕ} (ha : 3 ≤ a) : orderOf (scalar a) = period a := by
  by_cases three : a=3
  · subst a
    have one : scalar 3 = 1 := by decide +kernel
    simp [one,period]
  have four : 4 ≤ a := by omega
  by_cases ev : 2 ∣ a
  · have eq := (even_iff_two_dvd.mpr ev).neg_one_pow (α := ZMod (fib a))
    rw [period,if_neg three,if_pos ev]
    exact orderOf_eq_prime ((scalar_square (by omega)).trans eq) (scalar_ne_one four)
  · have odd : Odd a := Nat.odd_iff.mpr (by omega)
    have sq := (scalar_square (by omega : 1 ≤ a)).trans (odd.neg_one_pow (α := ZMod (fib a)))
    have big : 2 < fib a := lt_of_le_of_lt (by decide : 2 ≤ fib 3)
      ((fib_lt_fib (by decide : 2 ≤ 3)).mpr (by omega))
    have ne : (-1 : ZMod (fib a)) ≠ 1 := by
      intro h
      have z : ((2 : ℕ) : ZMod (fib a))=0 := by push_cast; linear_combination -h
      exact (not_le_of_gt big) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff ..).mp z))
    have fourth : scalar a ^ 4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,sq]; norm_num
    rw [period,if_neg three,if_neg ev]
    exact orderOf_eq_prime_pow (p:=2) (n:=1) (by simpa [sq] using ne) (by simpa using fourth)

theorem inclusion {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    included a b ↔ ∃ q, b = a*q ∧ q ≡ 1 [MOD period a] := by
  have arithmetic : included a b ↔ fib a ∣ fib b ∧ hit a (fib (b-1)) := by
    constructor
    · intro inc
      have first := inc (fib (b-1)) Nat.ModEq.rfl
      have second := inc (fib (b-1)+fib b) (by simp [hit,Nat.ModEq])
      have zero : fib b ≡ 0 [MOD fib a] := Nat.ModEq.add_left_cancel Nat.ModEq.rfl
        (by simpa using second.trans first.symm : fib (b-1)+fib b ≡ fib (b-1)+0 [MOD fib a])
      exact ⟨Nat.modEq_zero_iff_dvd.mp zero, first⟩
    · rintro ⟨divides,eq⟩ x hx
      exact (hx.of_dvd divides).trans eq
  rw [arithmetic]
  have congr (q : ℕ) (e : b = a*q) : hit a (fib (b-1)) ↔ q ≡ 1 [MOD period a] := by
    have d : fib a ∣ fib b := fib_dvd _ _ (e ▸ dvd_mul_right _ _)
    have up : fib (b+1) ≡ fib (b-1) [MOD fib b] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (scalar_pred (by omega : 1 ≤ b))
    rw [hit_cast (by omega),← (ZMod.natCast_eq_natCast_iff ..).mpr (up.of_dvd d),e,fib_multiple_succ]
    have fin : IsOfFinOrder (scalar a) := orderOf_pos_iff.mp (by rw [scalar_order ha]; unfold period; split_ifs <;> decide)
    simpa only [pow_one,scalar_order ha] using (fin.pow_eq_pow_iff_modEq (n:=q) (m:=1))
  constructor
  · rintro ⟨dv,hitb⟩
    obtain ⟨q,e⟩ := (fib_dvd_iff ha).mp dv
    exact ⟨q,e,(congr q e).mp hitb⟩
  · rintro ⟨q,e,res⟩
    exact ⟨fib_dvd _ _ (e ▸ dvd_mul_right _ _),(congr q e).mpr res⟩

/-- Membership as stated in the OEIS problem on Left to Solve. -/
def InA292794 (m : ℕ) : Prop := ∀ k : ℕ, 2 ≤ k → ¬ (m ≡ Nat.fib k [MOD Nat.fib (k + 1)])

theorem survives_original (x : ℕ) : survives x ↔ InA292794 x := by
  constructor
  · intro all k hk
    simpa only [hit,Nat.add_sub_cancel] using all (k+1) (by omega)
  · intro all t ht
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simpa only [hit,Nat.succ_sub_one] using all k (by omega)

end FibSieve
