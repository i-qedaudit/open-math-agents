import LunarIntervals
/-! Disjoint limiting ratios for the binary subsequences of lengths 2^j and 3*2^j. -/
namespace LunarSeparation
open LunarProfile LunarIntervals Filter
open scoped Topology
noncomputable section

def first (q : ℝ) := profile (5*q)/(5*profile q)
def second (q : ℝ) := (profile (11*q)/11+profile (21*q)/21)/profile q

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem certificates :
    upper 5 < lower 1 ∧ upper 3 < lower 15 ∧
    upper 11/11+upper 21/21 < (138527/1000000)*lower 1 ∧
    (138527/1000000)*upper 3 < lower 33/11+lower 63/21 := by decide +kernel

theorem separation : first 1 < 1/5 ∧ 1/5 < first 3 ∧
    second 1 < 138527/1000000 ∧ 138527/1000000 < second 3 := by
  have e (q : ℕ) (p : 0 < q) := enclosure p
  have h1 := e 1 (by decide)
  have h3 := e 3 (by decide)
  have h5 := e 5 (by decide)
  have h15 := e 15 (by decide)
  have h11 := e 11 (by decide)
  have h21 := e 21 (by decide)
  have h33 := e 33 (by decide)
  have h63 := e 63 (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h1 h3 h5 h15 h11 h21 h33 h63
  have t1 : (upper 5:ℝ) < lower 1 := by exact_mod_cast certificates.1
  have t3 : (upper 3:ℝ) < lower 15 := by exact_mod_cast certificates.2.1
  have liftQ (a b : ℚ) (h : a < b) : (a:ℝ) < b := Rat.cast_lt.mpr h
  have t11 : (upper 11:ℝ)/11+upper 21/21 < (138527/1000000)*lower 1 := by simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using liftQ _ _ certificates.2.2.1
  have t33 : (138527/1000000:ℝ)*upper 3 < lower 33/11+lower 63/21 := by simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using liftQ _ _ certificates.2.2.2
  have p1 := positive (show (0:ℝ)<1 by norm_num)
  have p3 := positive (show (0:ℝ)<3 by norm_num)
  norm_num only [first,second,mul_one,show (5:ℝ)*3=15 by norm_num,show (11:ℝ)*3=33 by norm_num,show (21:ℝ)*3=63 by norm_num]
  rw [div_lt_iff₀ (by positivity),lt_div_iff₀ (by positivity),div_lt_iff₀ p1,lt_div_iff₀ p3]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem no_limit {v : ℕ → ℝ} {a b : ℝ} (ne : a≠b)
    (lo : Tendsto (fun j : ℕ => v (2^j)) atTop (𝓝 a))
    (hi : Tendsto (fun j : ℕ => v (3*2^j)) atTop (𝓝 b)) :
    ¬ ∃ c, Tendsto v atTop (𝓝 c) := by
  have d : Tendsto (fun j : ℕ => 2^j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have tr : Tendsto (fun j : ℕ => 3*2^j) atTop atTop := tendsto_atTop_mono (fun j => by omega : ∀ j : ℕ,2^j ≤ 3*2^j) d
  rintro ⟨c,h⟩
  exact ne ((tendsto_nhds_unique lo (h.comp d)).trans (tendsto_nhds_unique hi (h.comp tr)).symm)

end
end LunarSeparation
