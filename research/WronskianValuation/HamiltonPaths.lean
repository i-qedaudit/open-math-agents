import AlternatingWords

/-! A partial fraction identity for paths visiting each point of a finite set. -/

namespace Wronskian
open Finset

variable {K : Type*} [DecidableEq K]

noncomputable def orders (s : Finset K) : Finset (List K) := s.toList.permutations.toFinset

theorem mem_orders {s : Finset K} {w : List K} :
    w ∈ orders s ↔ w.Nodup ∧ w.toFinset = s := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr s.nodup_toList, (List.toFinset_eq_of_perm _ _ h).trans s.toList_toFinset⟩
  · rintro ⟨hn,he⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hn s.nodup_toList (by simpa using he)

theorem cons_mem_orders {s : Finset K} {x : K} {w : List K} :
    x::w ∈ orders s ↔ x ∈ s ∧ w ∈ orders (s.erase x) := by
  simp only [mem_orders, List.nodup_cons, List.toFinset_cons]
  constructor
  · rintro ⟨⟨hn, hw⟩, rfl⟩
    exact ⟨mem_insert_self _ _, hw, (erase_insert (by simpa using hn)).symm⟩
  · rintro ⟨hx,hw,he⟩
    have hn : x ∉ w := by
      intro hm
      have : x ∈ w.toFinset := List.mem_toFinset.mpr hm
      rw [he] at this
      exact notMem_erase _ _ this
    exact ⟨⟨hn,hw⟩, he ▸ insert_erase hx⟩

theorem orders_expand (s : Finset K) (hs : s.Nonempty) :
    orders s = s.biUnion (fun x => (orders (s.erase x)).image (List.cons x)) := by
  ext w
  cases w with
  | nil => simp [mem_orders, hs.ne_empty, eq_comm]
  | cons x w => simp [cons_mem_orders]

variable [Field K]

theorem root_partial_fractions (s : Finset K) (hs : s.Nonempty) (x : K) (hx : x ∉ s) :
    (∑ a ∈ s, (a-x)⁻¹ * (∏ b ∈ s.erase a, (b-a))⁻¹) = (∏ b ∈ s, (b-x))⁻¹ := by
  let v : K → K := fun b => -b
  have hi : Set.InjOn v s := fun _ _ _ _ h => neg_injective h
  have he : ∀ i ∈ s, -x ≠ v i := by
    intro i h hi
    exact hx (neg_injective hi ▸ h)
  have h := Lagrange.eval_interpolate_not_at_node (s := s) (v := v) (1 : K → K) he
  rw [Lagrange.interpolate_one hi hs, Polynomial.eval_one, Lagrange.eval_nodal] at h
  simp only [v, neg_sub_neg, Pi.one_apply, mul_one, Lagrange.nodalWeight, prod_inv_distrib] at h
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm]
  convert h.symm using 2
  apply sum_congr rfl
  intro a _
  exact mul_comm _ _

theorem path_sum (s : Finset K) (x : K) (hx : x ∉ s) :
    (∑ w ∈ orders s, (gapsFrom x w)⁻¹) = (∏ y ∈ s, (y-x))⁻¹ := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    obtain rfl | hs := s.eq_empty_or_nonempty
    · have he : orders (∅ : Finset K) = {[]} := by ext w; cases w <;> simp [mem_orders]
      simp [he, gapsFrom]
    rw [orders_expand s hs, sum_biUnion]
    · calc
        (∑ a ∈ s, ∑ w ∈ (orders (s.erase a)).image (List.cons a), (gapsFrom x w)⁻¹) =
            ∑ a ∈ s, (a-x)⁻¹ * (∏ b ∈ s.erase a, (b-a))⁻¹ := by
          apply sum_congr rfl
          intro a ha
          rw [sum_image (fun u _ v _ h => (List.cons.inj h).2)]
          simp only [gapsFrom, mul_inv_rev, mul_comm _ ((a-x)⁻¹), ← mul_sum]
          rw [ih _ (erase_ssubset ha) a (notMem_erase _ _)]
        _ = _ := root_partial_fractions s hs x hx
    · intro a _ b _ hab
      apply disjoint_left.mpr
      rintro w hw hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hw
      obtain ⟨v,_,he⟩ := mem_image.mp hv
      exact hab (List.cons.inj he).1.symm

end Wronskian
