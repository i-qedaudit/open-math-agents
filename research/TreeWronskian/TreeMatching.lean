import TreeImbalance
import ContractedOrders
import MatchingSign

namespace TreeWronskian.ParentTree

open Finset Equiv
open scoped BigOperators Classical

/-- Signed imbalance for the vertex poset of an even ordered rooted tree with a perfect matching. -/
theorem imbalance_matching {m : ℕ} (T : ParentTree m) (hn : (m+1)%2=0) (M : Fin (m+1) → Fin (m+1))
    (hi : Function.Involutive M) (ha : ∀ v, T.graph.Adj v (M v)) :
    T.imbalance=(-1 : ℤ)^(crossingCount M)*(T.contractedOrders M).card := by
  rw [imbalance_domino,←T.domino_card hn M hi ha]
  have h (σ) (hs : σ ∈ T.dominoPerms) : (Perm.sign σ : ℤ)=(-1 : ℤ)^(crossingCount M) :=
    matched_sign hn M hi σ (T.domino_increasing hs) fun j => by
      simpa using T.consecutive_mate hn M hi ha hs (leftSlot j)
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,mul_comm]

theorem domino_empty_without_matching {m : ℕ} (T : ParentTree m) (hn : (m+1)%2=0)
    (h : ¬perfectMatching T.graph) : T.dominoPerms=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro σ hs
  apply h
  let M (v) := σ (slotPartner hn (σ.symm v))
  refine ⟨M,?_,?_⟩
  · intro v; simp [M,slotPartner_involutive hn _]
  · intro v
    obtain ⟨k,rfl⟩ := σ.surjective v
    obtain ⟨j,h|h⟩ := exists_slot hn k <;> subst k
    · simpa [M] using T.domino_adj hs j
    · simpa [M] using (T.domino_adj hs j).symm

theorem imbalance_zero_without_matching {m : ℕ} (T : ParentTree m) (hn : (m+1)%2=0)
    (h : ¬perfectMatching T.graph) : T.imbalance=0 := by
  rw [imbalance_domino,T.domino_empty_without_matching hn h,sum_empty]

/-- Coefficient of the tree Vandermonde at the uniform exponent p^a, for the unique matching M. -/
theorem prime_power_matching {m : ℕ} (T : ParentTree m) (p a : ℕ) [Fact p.Prime] (ha : a≠0)
    (hm : m+1=2*p^a) (M : Fin (m+1) → Fin (m+1))
    (hi : Function.Involutive M) (he : ∀ v, T.graph.Adj v (M v)) :
    T.coefficient ℤ (p^a) ≡ (-1 : ℤ)^(crossingCount M)*(T.contractedOrders M).card [ZMOD p] := by
  rw [←T.imbalance_matching (by omega) M hi he]
  exact T.prime_power_imbalance p a ha hm

end TreeWronskian.ParentTree
