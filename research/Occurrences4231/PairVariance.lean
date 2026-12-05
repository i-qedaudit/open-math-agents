import RarePairs

/-! A second-moment bound for averages over pairs sharing sample indices.
An off-diagonal dependent partner belongs to the set near i. -/

namespace PairVariance
open RarePairs Finset
variable {Ω I : Type*} (E : Obs Ω →ₗ[ℝ] ℝ)

def cov (f g : Obs Ω) := E (f*g)-E f*E g

theorem variance_sum (s : Finset I) (X : I → Obs Ω) :
    E ((∑ i ∈ s,X i)^2)-(E (∑ i ∈ s,X i))^2 = ∑ i ∈ s, ∑ j ∈ s, cov E (X i) (X j) := by
  simp only [cov,pow_two,Finset.sum_mul,Finset.mul_sum,map_sum,Finset.sum_sub_distrib]
  congr 1 <;> exact sum_comm

variable [DecidableEq I]

theorem row_bound (s t : Finset I) {i : I} (hi : i ∈ s) (f : I → ℝ) (V W : ℝ)
    (w₀ : 0 ≤ W) (hd : f i ≤ V) (hn : ∀ j ∈ s,j ≠ i → j ∈ t → f j ≤ W)
    (hf : ∀ j ∈ s,j ≠ i → j ∉ t → f j=0) :
    ∑ j ∈ s,f j ≤ V+t.card*W := by
  have h (j) (hj : j ∈ s) : f j ≤ (if j=i then V else 0)+(if j∈t then W else 0) := by
    by_cases eq : j=i
    · subst j; by_cases ht : i∈t <;> simp [ht] <;> linarith
    · by_cases ht : j∈t
      · simpa [eq,ht] using hn j hj eq ht
      · simp [eq,ht,hf j hj eq ht]
  calc
    _ ≤ ∑ j ∈ s, ((if j=i then V else 0)+(if j∈t then W else 0)) := sum_le_sum h
    _ = V+((s.filter (· ∈ t)).card:ℝ)*W := by
      have hd' : (∑ j ∈ s,if j=i then V else 0)=V := by simp [hi]
      rw [sum_add_distrib,hd',← sum_filter]; simp
    _ ≤ _ := by
      have hc : (s.filter (· ∈ t)).card ≤ t.card := card_le_card (fun j hj => (mem_filter.mp hj).2)
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) w₀) _

theorem variance_bound (s : Finset I) (near : I → Finset I) (D : ℕ) (X : I → Obs Ω)
    (V W : ℝ) (w₀ : 0 ≤ W) (hD : ∀ i ∈ s,(near i).card ≤ D)
    (diag : ∀ i ∈ s,cov E (X i) (X i) ≤ V)
    (joint : ∀ i ∈ s,∀ j ∈ s,j ≠ i → j ∈ near i → cov E (X i) (X j) ≤ W)
    (far : ∀ i ∈ s,∀ j ∈ s,j ≠ i → j ∉ near i → cov E (X i) (X j)=0) :
    E ((∑ i ∈ s,X i)^2)-(E (∑ i ∈ s,X i))^2 ≤ s.card*(V+D*W) := by
  rw [variance_sum]
  calc
    _ ≤ ∑ _i ∈ s, (V+D*W) := by
      apply sum_le_sum
      intro i hi
      have h := row_bound s (near i) hi (fun j => cov E (X i) (X j)) V W w₀
        (diag i hi) (joint i hi) (far i hi)
      exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hD i hi) w₀) _)
    _ = _ := by simp; ring

end PairVariance
