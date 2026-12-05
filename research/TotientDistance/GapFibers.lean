import TotientGap

open Finset

namespace TotientGap

/-- The smaller of the two candidates is in the source domain only if this inequality holds. -/
def negativeDivisors (v : ℕ) := (divisorsAboveOne v).filter fun d => v+2 ≤ weight d

def candidates (v : ℕ) :=
  ((divisorsAboveOne v).image (fun d => weight d + v)) ∪
    ((negativeDivisors v).image (fun d => weight d - v))

/-- A finite description of the full preimage at each positive level. -/
def fiber (v : ℕ) := (candidates v).filter fun n => 2 ≤ n ∧ gap n = v

theorem mem_fiber {v n : ℕ} (hv : 0 < v) :
    n ∈ fiber v ↔ 2 ≤ n ∧ gap n = v := by
  rw [fiber, mem_filter, and_iff_right_iff_imp]
  rintro ⟨hn,he⟩
  obtain ⟨d,hd,hdiv,hgap⟩ := attained hn
  have hdis : Nat.dist n (weight d) = v := hgap.symm.trans he
  have hdv := divisor_dvd_distance hdiv
  rw [hdis] at hdv
  have hmem := (mem_above hv).2 ⟨hd,hdv⟩
  unfold Nat.dist at hdis
  rcases le_total (weight d) n with h | h
  · exact mem_union_left _ (mem_image.mpr ⟨d,hmem,by omega⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨d,mem_filter.mpr ⟨hmem,by omega⟩,by omega⟩)

theorem index_bound {v n : ℕ} (hv : 0 < v) (hn : 2 ≤ n) (he : gap n = v) :
    n ≤ v^2 := by
  obtain ⟨d,hd,hdiv,hgap⟩ := attained hn
  have hdv := divisor_dvd_distance hdiv
  rw [← hgap,he] at hdv
  have hdle := Nat.le_of_dvd hv hdv
  have hφ := Nat.totient_lt d hd
  have hw : weight d ≤ v*(v-1) := Nat.mul_le_mul hdle (by omega)
  have hsum : v*(v-1) + v = v^2 := by
    calc
      _ = v*((v-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hv]; ring
  unfold Nat.dist at hgap
  omega

theorem full_fiber {v : ℕ} (hv : 0 < v) :
    {n : ℕ | 2 ≤ n ∧ gap n = v} = (fiber v : Set ℕ) :=
  Set.ext fun _ => (mem_fiber hv).symm

theorem full_fiber_finite {v : ℕ} (hv : 0 < v) :
    {n : ℕ | 2 ≤ n ∧ gap n = v}.Finite := by
  rw [full_fiber hv]
  exact (fiber v).finite_toSet

private theorem candidate_card (v : ℕ) :
    (fiber v).card ≤ (divisorsAboveOne v).card + (negativeDivisors v).card := by
  calc
    _ ≤ (candidates v).card := card_filter_le ..
    _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

theorem card_above {v : ℕ} (hv : 0 < v) :
    (divisorsAboveOne v).card = v.divisors.card - 1 :=
  card_erase_of_mem (Nat.mem_divisors.mpr ⟨one_dvd _,hv.ne'⟩)

private theorem negative_large {v d : ℕ} (hd : d ∈ negativeDivisors v) : v < d^2 := by
  have h := (mem_filter.mp hd).2
  have h' := weight_le_sq d
  omega

/-- Pair each eligible lower-sign divisor with its complementary divisor. -/
theorem negative_card {v : ℕ} (hv : 0 < v) :
    (negativeDivisors v).card ≤ v.divisors.card / 2 := by
  let S := negativeDivisors v
  have hsub : S ⊆ v.divisors := fun d hd => (mem_erase.mp (mem_filter.mp hd).1).2
  have himg : S.card ≤ (v.divisors \ S).card := by
    apply card_le_card_of_injOn (fun d => v/d)
    · intro d hd
      have hdiv := Nat.dvd_of_mem_divisors (hsub hd)
      have he := Nat.div_mul_cancel hdiv
      have hbig := negative_large hd
      have hlt : v/d < d := by
        by_contra! h
        have := Nat.mul_le_mul_right d h
        nlinarith
      refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdiv,hv.ne'⟩, ?_⟩
      intro hsmall
      have hi := negative_large hsmall
      have := Nat.mul_le_mul_left (v/d) hlt.le
      nlinarith
    · intro d hd e he h
      have hinv (a : ℕ) (ha : a ∈ S) : v / (v/a) = a :=
        Nat.div_div_self (Nat.dvd_of_mem_divisors (hsub ha)) hv.ne'
      change v/d = v/e at h
      rw [← hinv d hd, ← hinv e he, h]
  rw [card_sdiff_of_subset hsub] at himg
  have := card_le_card hsub
  change S.card ≤ _
  omega

/-- An upper bound saving at least the lower signs attached to small divisors. -/
theorem fiber_bound {v : ℕ} (hv : 0 < v) :
    (fiber v).card ≤ v.divisors.card - 1 + v.divisors.card / 2 := by
  exact (candidate_card v).trans (Nat.add_le_add (card_above hv).le (negative_card hv))

private theorem three_divisors {v : ℕ} (hv : 2 ≤ v) (hc : ¬v.Prime) : 3 ≤ v.divisors.card := by
  let r := v.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr₁ := hr.one_lt
  have hrv : r < v := by
    apply lt_of_le_of_ne (Nat.minFac_le (by omega))
    intro h
    exact hc (h ▸ hr)
  have hsub : ({1,r,v} : Finset ℕ) ⊆ v.divisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _,by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩
  simpa [show 1 ≠ r by omega, show 1 ≠ v by omega, hrv.ne] using card_le_card hsub

theorem composite_strict {v : ℕ} (hv : 2 ≤ v) (hc : ¬v.Prime) :
    (fiber v).card < 2*(v.divisors.card - 1) := by
  have := three_divisors hv hc
  have := fiber_bound (show 0 < v by omega)
  omega

end TotientGap
