import LunarGaps

/-! Every gap in the support of a divisor is tested by its length and the next two bits. -/
namespace LunarRules
open LunarSupports LunarGaps Finset

def rule (a : Finset ℕ) (e m i j : ℕ) :=
  j ≤ i+m+1 ∧ (i+m < j+2 → j+2∈a ∨ (e=1 ∧ j+1∈a)) ∧
    (e=0 → i+m < j+1 → j+1∈a)

theorem local_rule {a : Finset ℕ} {e m i j : ℕ} (he : e ≤ 1) (hm : 3 ≤ m) (adj : Adjacent a i j) :
    (∀ t, i+m < t → t ≤ j+2 → head a e t) ↔ rule a e m i j := by
  constructor
  · intro ok
    refine ⟨?_,?_,?_⟩
    · by_contra! fail
      obtain ⟨k,hk,kl,ku⟩ := ok (i+m+1) (by omega) (by omega)
      have := adj.2.2.2 k hk (by omega)
      omega
    · intro need
      obtain ⟨k,hk,kl,ku⟩ := ok (j+2) need le_rfl
      by_cases eq : k=j+2
      · exact Or.inl (eq ▸ hk)
      · have a1 : k=j+1 := by omega
        exact Or.inr ⟨by omega,a1 ▸ hk⟩
    · intro z need
      obtain ⟨k,hk,kl,ku⟩ := ok (j+1) need (by omega)
      have eq : k=j+1 := by omega
      exact eq ▸ hk
  · rintro ⟨cap,later,early⟩ t lo hi
    rcases (show t=j ∨ t=j+1 ∨ t=j+2 by omega) with ht|ht|ht
    · exact ⟨j,adj.2.1,by omega,by omega⟩
    · rw [ht] at lo ⊢
      by_cases z : e=0
      · exact ⟨j+1,early z lo,le_rfl,by omega⟩
      · exact ⟨j,adj.2.1,by omega,by omega⟩
    · rw [ht] at lo ⊢
      rcases later lo with hl|⟨e1,hl⟩
      · exact ⟨j+2,hl,le_rfl,by omega⟩
      · exact ⟨j+1,hl,by omega,by omega⟩

theorem characterization {a : Finset ℕ} {p m : ℕ} (hm : 3 ≤ m)
    (last : p∈a) (bounded : ∀ i∈a, i ≤ p) :
    divides a (target (p+m) 2) ↔ 0∈a ∧ 2∉a ∧ ∀ i j, Adjacent a i j → rule a (headSize a) m i j := by
  constructor
  · intro h
    obtain ⟨z,two⟩ := divisor_endpoints (by decide : 0 < 2) h
    refine ⟨z,two,fun i j adj => ?_⟩
    exact (local_rule (head_bound _) hm adj).mp ((divisor_gaps z two last bounded hm).mp h i j adj)
  · rintro ⟨z,two,ok⟩
    apply (divisor_gaps z two last bounded hm).mpr
    intro i j adj
    exact (local_rule (head_bound _) hm adj).mpr (ok i j adj)

end LunarRules
