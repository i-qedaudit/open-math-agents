import SquareProgressions

/-! A bounded enumeration by least prime factor. The completeness proof is uniform in
the divisor count and the bound. The finite certificates only need completeness. -/
namespace SquareProgressions

def primesBetween (lo hi : ℕ) : List ℕ :=
  (List.range' lo (hi + 1 - lo)).filter fun p => decide (2 ≤ p) && p.minFac == p

theorem mem_primesBetween {p lo hi : ℕ} (hp : p.Prime) (hl : lo ≤ p) (hh : p ≤ hi) :
    p ∈ primesBetween lo hi := by
  simp only [primesBetween, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨List.mem_range'.mpr ⟨p - lo, by omega, by simp; omega⟩, Nat.prime_def_minFac.mp hp⟩

def rootCandidates : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | fuel + 1, d, lo, cap =>
    if d = 1 then [1] else
      (if d = 3 then primesBetween lo cap else []) ++
      (primesBetween lo cap.sqrt).flatMap fun p =>
        (List.range (Nat.log p cap + 1)).flatMap fun e =>
          if 0 < e ∧ (2 * e + 1) ∣ d then
            (rootCandidates fuel (d / (2 * e + 1)) (p + 1) (cap / p ^ e)).map (p ^ e * ·)
          else []

theorem rootCandidates_complete {fuel d lo cap x : ℕ} (hx : 0 < x) (hcap : x ≤ cap)
    (hfuel : x < 2 ^ fuel) (hd : tauSq x = d)
    (hlo : ∀ q, q.Prime → q ∣ x → lo ≤ q) : x ∈ rootCandidates fuel d lo cap := by
  induction fuel generalizing d lo cap x with
  | zero => simp at hfuel; omega
  | succ k ih =>
    by_cases hd1 : d = 1
    · have hx1 := tauSq_eq_one.mp (hd.trans hd1)
      simp [rootCandidates, hd1, hx1]
    rw [rootCandidates, if_neg hd1, List.mem_append]
    by_cases hxprime : x.Prime
    · left
      have hd3 : d = 3 := hd.symm.trans (tauSq_prime hxprime)
      simpa [hd3] using mem_primesBetween hxprime (hlo x hxprime dvd_rfl) hcap
    right
    have hx1 : x ≠ 1 := fun h => hd1 (hd.symm.trans (tauSq_eq_one.mpr h))
    let p := x.minFac
    let e := x.factorization p
    let y := x / p ^ e
    have hp : p.Prime := Nat.minFac_prime hx1
    have hpx : p ∣ x := Nat.minFac_dvd x
    have he : 0 < e := hp.factorization_pos_of_dvd hx.ne' hpx
    have hy : 0 < y := Nat.ordCompl_pos p hx.ne'
    have hxy : p ^ e * y = x := Nat.ordProj_mul_ordCompl_eq_self x p
    have hpow : p ^ e ≤ x := Nat.ordProj_le p hx.ne'
    have hp2 : 2 ≤ p ^ e := calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have hdxy : (2 * e + 1) * tauSq y = d := calc
      _ = tauSq (p ^ e * y) := by
        rw [tauSq_mul ((Nat.coprime_ordCompl hp hx.ne').pow_left e), tauSq_prime_pow hp]
      _ = d := hxy ▸ hd
    have htd : (2 * e + 1) ∣ d := ⟨_, hdxy.symm⟩
    have hpy : p ≤ cap.sqrt := Nat.le_sqrt.mpr (by
      simpa [p, sq] using (Nat.minFac_sq_le_self hx hxprime).trans hcap)
    refine List.mem_flatMap.mpr ⟨p, mem_primesBetween hp (hlo p hp hpx) hpy, ?_⟩
    refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr (by
      have := Nat.le_log_of_pow_le hp.one_lt (hpow.trans hcap)
      omega), ?_⟩
    rw [if_pos ⟨he, htd⟩]
    refine List.mem_map.mpr ⟨y, ?_, hxy⟩
    apply ih hy (Nat.div_le_div_right hcap)
    · have h2 : 2 * y ≤ x := hxy ▸ Nat.mul_le_mul_right y hp2
      rw [pow_succ] at hfuel
      omega
    · rw [← hdxy, Nat.mul_div_cancel_left _ (by omega)]
    · intro q hq hqy
      have hqx := hqy.trans (Nat.ordCompl_dvd x p)
      have hle : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqx
      have hne : p ≠ q := by
        rintro rfl
        exact Nat.not_dvd_ordCompl hp hx.ne' hqy
      omega

end SquareProgressions
