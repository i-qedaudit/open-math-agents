import LiftEntry

/-! Repeated multiplication by -2 and the first time an odd residue reaches zero. -/
namespace LiftDyadic
open LiftCore LiftBags LiftFamily LiftTail LiftEntry

def power (i : ℕ) : ℕ := 2^(i+1)

@[simp] theorem power_zero : power 0=2 := rfl
theorem power_succ (i : ℕ) : power (i+1)=2*power i := pow_succ' 2 _
theorem power_mono {i j : ℕ} (h : i≤j) : power i≤power j := Nat.pow_le_pow_right (by decide) (by omega)
theorem power_ge (i : ℕ) : 2≤power i := power_mono (i:=0) (by omega)
theorem power_even (i : ℕ) : power i%2=0 := by simp [power,pow_succ]
theorem product (v h : ℕ) : power v*power h=2^(h+v+2) := by
  simp only [power,← pow_add]
  congr 1
  omega

private theorem rep_top_iff {B : ℤ} (hb : 0<B) (z : ℤ) : rep B z=B ↔ B∣z := by
  constructor
  · intro eq
    have md := (rep_mod B z).symm
    rw [eq] at md
    exact Int.modEq_zero_iff_dvd.mp (md.trans (Int.modEq_zero_iff_dvd.mpr (dvd_refl B)))
  · intro div
    exact (rep_congr (Int.modEq_zero_iff_dvd.mpr div)).trans (rep_zero hb)

theorem hit {v j : ℕ} {d : ℤ} (pos : 0 ≤ d) (odd : d%2=1) :
    rep (power v) ((-2:ℤ)^j*d) = power v ↔ v+1≤j := by
  lift d to ℕ using pos with n
  have cop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ⟨n/2,by omega⟩
  rw [rep_top_iff (by have := power_ge v; omega),Int.natCast_dvd]
  have norm : ((-2:ℤ)^j*(n:ℤ)).natAbs=2^j*n := by
    simp [Int.natAbs_mul,Int.natAbs_pow]
  rw [norm]
  constructor
  · intro div
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp ((cop.pow_left (v+1)).dvd_of_dvd_mul_right div)
  · intro le
    exact dvd_mul_of_dvd_left ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mpr le) _

def pushed (B : ℕ) (e : Bag) (j : ℕ) := e.map (fun d => rep B ((-2:ℤ)^j*d))

theorem pushed_zero {B : ℕ} {e : Bag} (bd : ∀ d∈e, 1≤d ∧ d≤B) : pushed B e 0=e := by
  change e.map _=e
  rw [← Multiset.map_id e]
  conv_lhs => rw [Multiset.map_id]
  apply Multiset.map_congr rfl
  intro d hd
  simpa using rep_same (bd d hd)

theorem pushed_succ (B : ℕ) (e : Bag) (j : ℕ) : (pushed B e j).map (move B)=pushed B e (j+1) := by
  unfold pushed
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro d _
  change rep B (-2*rep B ((-2:ℤ)^j*d))=rep B ((-2:ℤ)^(j+1)*d)
  rw [pow_succ',mul_assoc]
  exact rep_congr ((rep_mod B ((-2:ℤ)^j*d)).mul_left (-2))

theorem before (v q j : ℕ) (hj : j≤v) {l : ℤ} (mem : l∈pushed (power v) (excess (power v) q) j) :
    1≤l ∧ l<power v := by
  obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp mem
  have bd := excess_digits (power_ge v) (power_even v) q hd
  have repBd := rep_bound (B:=(power v:ℤ)) (by have := power_ge v; omega) ((-2:ℤ)^j*d)
  have ne := (hit (v:=v) (j:=j) (by omega : 0≤d) bd.2.2).not.mpr (by omega)
  omega

theorem after (v q : ℕ) : pushed (power v) (excess (power v) q) (v+1) =
    (power v*q+2) • {(power v:ℤ)} := by
  have p : pushed (power v) (excess (power v) q) (v+1) =
      Multiset.replicate (pushed (power v) (excess (power v) q) (v+1)).card (power v:ℤ) := by
    apply Multiset.eq_replicate_card.mpr
    intro a mem
    obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp mem
    have bd := excess_digits (power_ge v) (power_even v) q hd
    exact (hit (v:=v) (j:=v+1) (by omega : 0≤d) bd.2.2).mpr (le_refl _)
  simpa [pushed,excess_card,Multiset.nsmul_singleton] using p

end LiftDyadic
