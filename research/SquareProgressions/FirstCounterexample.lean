import RootEnumeration

/-! Two finite interval certificates for the counterexample at index 284. -/
namespace SquareProgressions

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def scales284 : List ℕ :=
  [9240, 10920, 14280, 15120, 15960, 17160, 19320, 20790, 22440, 22680, 23760]

private def roots284 : List ℕ :=
  [120120, 157080, 166320, 175560, 185640, 196560, 207480, 212520, 249480,
   251160, 257040, 267960, 270270, 271320, 286440, 287280, 291720, 294840,
   308880, 316680, 326040, 328440, 338520, 341880, 347760, 353430, 367080,
   378840, 385560, 394680, 395010, 397320, 403920, 404040, 408408]

private theorem cover_scales : (rootCandidates 20 567 2 23760).all scales284.contains = true := by
  decide +kernel

private theorem cover_roots : (rootCandidates 20 1701 2 412554).all roots284.contains = true := by
  decide +kernel

private theorem small_scale {x : ℕ} (hx : 0 < x) (hcap : x ≤ 23760) (h : tauSq x = 567) :
    x ∈ scales284 := by
  have hm := rootCandidates_complete (fuel := 20) hx hcap (by norm_num; omega) h
    (lo := 2) (fun _ hq _ => hq.two_le)
  simpa using List.all_eq_true.mp cover_scales x hm

private theorem small_root {x : ℕ} (hx : 0 < x) (hcap : x ≤ 412554) (h : tauSq x = 1701) :
    x ∈ roots284 := by
  have hm := rootCandidates_complete (fuel := 20) hx hcap (by norm_num; omega) h
    (lo := 2) (fun _ hq _ => hq.two_le)
  simpa using List.all_eq_true.mp cover_roots x hm

theorem root_count284 :
    ((Finset.Icc 1 412554).filter (fun r => tauSq r = 1701)).card = 35 := by
  have check : ∀ r ∈ roots284, 0 < r ∧ r ≤ 412554 ∧
      (∏ q ∈ r.primeFactors, (2 * r.factorization q + 1)) = 1701 := by decide +kernel
  have hs : (Finset.Icc 1 412554).filter (fun r => tauSq r = 1701) = roots284.toFinset := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
    constructor
    · rintro ⟨⟨hpos, hcap⟩, hτ⟩
      exact small_root hpos hcap hτ
    · intro hr
      obtain ⟨hpos, hcap, hτ⟩ := check r hr
      exact ⟨⟨hpos, hcap⟩, (tauSq_product hpos.ne').trans hτ⟩
  rw [hs]
  decide +kernel

theorem leastScale284 : leastScale 284 = 23760 := by
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by decide, by decide, ?_⟩
    rw [tauSq_product (by decide)]
    decide +kernel
  · intro x hx
    obtain ⟨hxpos, hcop, hτ⟩ := hx
    by_contra! h
    have hm := small_scale hxpos h.le hτ
    have check : ∀ r ∈ scales284, r.Coprime 1547 → 23760 ≤ r := by decide +kernel
    exact h.not_ge (check x hm hcop)

theorem progression284 : Progression 284 120120 291720 394680 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    rw [tauSq_product (by decide)] <;> decide +kernel

private theorem no_earlier_middle :
    ∀ y ∈ roots284, y < 291720 → ∀ x ∈ roots284, x < y → ∀ z ∈ roots284,
      x ^ 2 + z ^ 2 ≠ 2 * y ^ 2 := by
  decide +kernel

theorem term284 : term 284 = 85100558400 := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨120120, 291720, 394680, progression284, rfl⟩
  · rintro v ⟨x, y, z, ⟨hx, hxy, hyz, hap, hτx, hτy, hτz⟩, rfl⟩
    by_contra! h
    have hy : y < 291720 := by
      by_contra! h'
      have hs := Nat.pow_le_pow_left h' 2
      norm_num at hs
      omega
    have hz : z ≤ 412554 := by
      by_contra! h'
      have hs := Nat.pow_le_pow_left h' 2
      norm_num at hs
      omega
    exact no_earlier_middle y (small_root (by omega) (by omega) hτy) hy
      x (small_root hx (by omega) hτx) hxy z (small_root (by omega) hz hτz) hap

theorem unique_minimizer284 {x y z : ℕ} (h : Progression 284 x y z)
    (hmin : y ^ 2 = term 284) : (x, y, z) = (120120, 291720, 394680) := by
  rw [term284] at hmin
  have hy : y = 291720 :=
    (Nat.pow_left_strictMono (by decide : 2 ≠ 0)).injective hmin
  subst y
  obtain ⟨hx, hxy, hyz, hap, hτx, _, hτz⟩ := h
  have hz : z ≤ 412554 := by
    by_contra! h'
    have hs := Nat.pow_le_pow_left h' 2
    norm_num at hs hap
    omega
  have check : ∀ a ∈ roots284, a < 291720 → ∀ b ∈ roots284,
      a ^ 2 + b ^ 2 = 2 * 291720 ^ 2 → a = 120120 ∧ b = 394680 := by decide +kernel
  obtain ⟨rfl, rfl⟩ := check x (small_root hx (by omega) hτx) hxy z
    (small_root (by omega) hz hτz) hap
  rfl

theorem counterexample284 : term 284 < 169 * leastScale 284 ^ 2 := by
  rw [term284, leastScale284]
  decide

theorem conjecture_false : ¬ Conjecture :=
  fun h => counterexample284.ne (h 284 (by decide))

end SquareProgressions
