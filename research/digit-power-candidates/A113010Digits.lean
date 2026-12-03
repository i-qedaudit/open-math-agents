import A113010Counting

/-! First significant digits and terminal zeros among powers surviving the two tests. -/

namespace A113010Candidates

theorem prefix_implies_length {d s m p : ℕ} (hm : 0 < m) (hmd : m ≤ d)
    (hlo : 10^(m-1) ≤ p) (hhi : p < 10^m) (h : HasPrefix d s m p) :
    decimalLength (d^s)=d := by
  apply (length_bounds (by omega : 0<d)).mpr
  have low : 10^(d-1) = 10^(m-1)*10^(d-m) := by
    rw [← pow_add]; congr 1; omega
  have high : 10^m*10^(d-m) = 10^d := by
    rw [← pow_add]; congr 1; omega
  refine ⟨?_,?_⟩
  · rw [low]
    exact (Nat.mul_le_mul_right _ hlo).trans h.1
  · rw [←high]
    exact h.2.trans_le (Nat.mul_le_mul_right _ hhi)

theorem decimal_zero_suffix {d s k : ℕ} (hk : 0<k) (hs : k ≤ s) :
    10^k ∣ d^s ↔ 10 ∣ d := by
  constructor
  · intro h
    have h10 : 10 ∣ d^s := (dvd_pow_self 10 hk.ne').trans h
    have h2 := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 10).trans h10)
    have h5 := (by decide : Nat.Prime 5).dvd_of_dvd_pow ((by decide : 5 ∣ 10).trans h10)
    exact (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
  · intro h10
    exact (pow_dvd_pow_of_dvd h10 k).trans (Nat.pow_dvd_pow d hs)

def zeroClasses : Finset (Fin 90 × Fin 18) :=
  Finset.univ.filter fun ar => ar.1.val%10=0 ∧ ar.1.val^(ar.2.val+18)%9=ar.2.val%9

theorem zeroClasses_card : zeroClasses.card=18 := by decide +kernel

/-- Once the leading block fits, its intervening power is the unique candidate. -/
theorem prefix_candidate_iff {d s m p : ℕ} (hd : 10 ≤ d) (hm : 0 < m) (hmd : m ≤ d)
    (hp : 0 < p) (hlo : 10^(m-1) ≤ p) (hhi : p < 10^m) :
    (Candidate d s ∧ HasPrefix d s m p) ↔
      (phase d (offset m p) ≤ (s:ℝ) ∧ (s:ℝ) < phase d (offset m (p+1))) ∧ d^s%9=s%9 := by
  constructor
  · rintro ⟨hc,hpfx⟩
    exact ⟨(prefix_strip hd hmd hp).mp hpfx,hc.2⟩
  · rintro ⟨hphase,hres⟩
    have hpfx := (prefix_strip hd hmd hp).mpr hphase
    exact ⟨⟨prefix_implies_length hm hmd hlo hhi hpfx,hres⟩,hpfx⟩

end A113010Candidates
