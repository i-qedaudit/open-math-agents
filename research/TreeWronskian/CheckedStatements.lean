import JointPinFormula

open Equiv Finset MvPolynomial TreeWronskian TreeWronskian.ParentTree
open scoped BigOperators Classical

example {m : ℕ} (T : ParentTree m) (p a : ℕ) [Fact p.Prime] (ha : a≠0) (hm : m+1=2*p^a) :
    (orderedVand (T.position (X : Fin m → MvPolynomial (Fin m) ℤ))).coeff (Wronskian.uniform (p^a)) ≡
      ∑ σ ∈ (univ.filter fun σ : Perm (Fin (m+1)) => ∀ j, σ.symm (T.parent j)<σ.symm j.succ),
        (Perm.sign σ : ℤ) [ZMOD p] := by
  have he : (univ.filter fun σ : Perm (Fin (m+1)) => ∀ j, σ.symm (T.parent j)<σ.symm j.succ) =
      T.extensionPerms := by ext σ; simp only [mem_filter,mem_univ,true_and,extension_order]
  rw [he]
  exact T.prime_power_imbalance p a ha hm

example {m : ℕ} (T : ParentTree m) (p a : ℕ) [Fact p.Prime] (ha : a≠0) (hm : m+1=2*p^a)
    (hn : ¬∃ M : Fin (m+1) → Fin (m+1), Function.Involutive M ∧ ∀ v, T.graph.Adj v (M v)) :
    (orderedVand (T.position (X : Fin m → MvPolynomial (Fin m) ℤ))).coeff
      (Wronskian.uniform (p^a)) ≡ 0 [ZMOD p] := T.prime_power_vanish p a ha hm hn

example {m : ℕ} (T : ParentTree m) (p a : ℕ) [Fact p.Prime] (ha : a≠0) (hm : m+1=2*p^a)
    (M : Fin (m+1) → Fin (m+1)) (hi : Function.Involutive M) (he : ∀ v, T.graph.Adj v (M v)) :
    (orderedVand (T.position (X : Fin m → MvPolynomial (Fin m) ℤ))).coeff (Wronskian.uniform (p^a)) ≡
      (-1 : ℤ)^((((heads M) ×ˢ (heads M)).filter (fun v => v.1<v.2 ∧ v.2<M v.1 ∧ M v.1<M v.2)).card) *
        ((univ.filter fun f : Fin (m+1) → Fin ((m+1)/2) =>
          (∀ v, f (M v)=f v) ∧ (∀ u v, f u=f v → u=v ∨ u=M v) ∧ ∀ j, f (T.parent j)≤f j.succ).card : ℤ) [ZMOD p] := by
  have hc : (((heads M) ×ˢ (heads M)).filter (fun v => v.1<v.2 ∧ v.2<M v.1 ∧ M v.1<M v.2)).card = crossingCount M := by
    unfold crossingCount
    apply congrArg Finset.card
    ext v
    simp [crossing]
  rw [hc]
  exact T.prime_power_matching p a ha hm M hi he

example {m : ℕ} (q : ℕ) (cuts : Fin m → Bool) :
    (∑ σ : Perm (Fin (m+1)), (Perm.sign σ : ℤ)*(pinnedWalk q cuts (fun i => (σ i).val) 0 : ℤ)) =
      (q.factorial : ℤ)^m *
      (orderedVand ((spiderTree cuts).position (X : Fin m → MvPolynomial (Fin m) ℤ))).coeff (Wronskian.uniform q) :=
  signed_pinned_coefficient q cuts

example {m : ℕ} (p a : ℕ) [Fact p.Prime] (ha : a≠0) (hm : m+1=2*p^a) (cuts : Fin m → Bool) :
    (∑ σ : Perm (Fin (m+1)), (Perm.sign σ : ℤ)*(pinnedWalk (p^a) cuts (fun i => (σ i).val) 0 : ℤ)) /
      (((p^a).factorial : ℤ)^m) ≡ (spiderTree cuts).imbalance [ZMOD p] :=
  pinned_weight_congruence p a ha hm cuts

example (spacings : List ℕ) (p a : ℕ) [Fact p.Prime] (ha : a≠0) (hm : spacings.sum+1=2*p^a) :
    (∑ σ : Perm (Fin (spacings.reverse.sum+1)), (Perm.sign σ : ℤ)*
      (pinnedWalk (p^a) (armStarts spacings.reverse) (fun i => (σ i).val) 0 : ℤ)) /
      (((p^a).factorial : ℤ)^spacings.reverse.sum) ≡
      (if (spacings.map (fun d => d%2)).sum=1 then
        (((p^a-1).factorial/(spacings.map (fun d => (d/2).factorial)).prod : ℕ) : ℤ) else 0) [ZMOD p] := by
  simpa only [oddParts,halves,List.map_map,Function.comp_def] using joint_pin_reading_order spacings p a ha hm
