import DyadicSparseCore

/-! Cancelling the powers of two in a string of unit-top steps. -/
namespace DyadicTailArithmetic
open LiftCore LiftBags DyadicSparseCore

theorem top_iff {B : ℕ} (hb : 0<B) (d : ℤ) : rep B d=B ↔ (B:ℤ)∣d := by
  constructor
  · intro eq
    have h := (rep_mod B d).symm
    rw [eq] at h
    exact Int.modEq_zero_iff_dvd.mp (h.trans (Int.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  · intro h
    exact (rep_congr (Int.modEq_zero_iff_dvd.mpr h)).trans (rep_zero (by exact_mod_cast hb))

theorem rep_scale {Q m : ℕ} (hq : 0 < Q) (hm : 0 < m) (d : ℤ) :
    rep (Q*m:ℕ) ((Q:ℤ)*d)=(Q:ℤ)*rep m d := by
  have h := rep_bound (by exact_mod_cast hm : (0:ℤ) < m) d
  have pos : (0:ℤ)<Q := by exact_mod_cast hq
  rw [Nat.cast_mul]
  exact (rep_congr (Int.ModEq.mul_left' (c:=(Q:ℤ)) (rep_mod (m:ℤ) d).symm)).trans
    (rep_same ⟨by nlinarith,mul_le_mul_of_nonneg_left h.2 pos.le⟩)

theorem atoms_scale {Q m : ℕ} (hq : 0 < Q) (hm : 0 < m) (xs : Weights) :
    atoms (Q*m) Q xs=(atoms m 1 xs).map (fun d : ℤ => (Q:ℤ)*d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [atoms,pair,one_mul,Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,
      ←mul_neg,rep_scale hq hm,ih]

def scale (q : ℤ) (xs : Weights) : Weights := xs.map (fun a => (q*a.1,a.2))

theorem atoms_one_scale (B : ℕ) (q : ℤ) (xs : Weights) : atoms B 1 (scale q xs)=atoms B q xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [scale,List.map_cons,atoms,one_mul] at ih ⊢; rw [ih]

theorem transfer {B Q m : ℕ} (base : B=Q*m) (hq : 0 < Q) (hm : 0 < m) {xs ys : Weights}
    (eq : atoms m 1 xs=atoms m 1 ys) : state B Q xs=state B 1 (scale Q ys) := by
  rw [state,state,atoms_one_scale,base,atoms_scale hq hm,atoms_scale hq hm,eq]

private theorem cancel_power {B h m j : ℕ} (base : B=2^(h+1)*m) (le : j≤h) (d : ℤ)
    (hit : (B:ℤ)∣(2:ℤ)^j*d) : (2*(m:ℤ))∣d := by
  obtain ⟨r,hr⟩ := pow_dvd_pow (2:ℤ) le
  have hit' : (B:ℤ)∣(2:ℤ)^h*d := by
    rw [hr]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using dvd_mul_of_dvd_right hit r
  obtain ⟨k,eq⟩ := hit'
  have b : (B:ℤ)=(2:ℤ)^h*(2*m) := by rw [base,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]; ring
  refine ⟨k,mul_left_cancel₀ (show (2:ℤ)^h≠0 by positivity) ?_⟩
  rw [eq,b]
  ring

theorem before {B h m j : ℕ} (hb : 0<B) (base : B=2^(h+1)*m) (le : j≤h)
    (xs : Weights) (avoid : ∀ a∈xs, ¬(2*(m:ℤ))∣a.1) :
    (B:ℤ)∉atoms B ((2:ℤ)^j) xs := by
  induction xs with
  | nil => simp [atoms]
  | cons a xs ih =>
    intro mem
    rcases Multiset.mem_add.mp mem with term|tail
    · have bad := avoid a List.mem_cons_self
      apply bad
      apply cancel_power base le
      rcases Multiset.mem_add.mp (Multiset.mem_nsmul.mp term).2 with f|f
      · exact (top_iff hb _).mp (Multiset.mem_singleton.mp f).symm
      · exact (dvd_neg.mp ((top_iff hb _).mp (Multiset.mem_singleton.mp f).symm))
    · exact ih (fun z hz => avoid z (List.mem_cons_of_mem _ hz)) tail

theorem track {B k : ℕ} (hb : 2≤B) (even : B%2=0) (xs : Weights)
    (miss : ∀ i : ℕ, i<k → (B:ℤ)∉atoms B ((2:ℤ)^i) xs) {j : ℕ} (le : j≤k) :
    (advance (B:ℤ))^[j] (state B 1 xs)=state B ((2:ℤ)^j) xs := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega),pow_succ']
    exact (DyadicSparseCore.step hb even _ xs (miss j (by omega))).2

end DyadicTailArithmetic
