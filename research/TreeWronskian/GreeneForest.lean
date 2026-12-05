import HamiltonPaths

namespace TreeWronskian

open Finset Wronskian
open scoped BigOperators Classical

variable {V : Type*} [LinearOrder V]

/-- The parent of each letter must already have left the set of unvisited vertices. -/
def respects (p : V → V) : List V → Prop
  | [] => True
  | a::w => p a ∉ a::w ∧ respects p w

noncomputable def extensionsOn (p : V → V) (s : Finset V) : Finset (List V) :=
  (orders s).filter (respects p)

def roots (p : V → V) (s : Finset V) := s.filter fun i => p i ∉ s
def internal (p : V → V) (s : Finset V) := s.filter fun i => p i ∈ s

theorem cons_extension {p : V → V} {a : V} {s : Finset V} {w : List V} :
    a::w ∈ extensionsOn p s ↔ a ∈ roots p s ∧ w ∈ extensionsOn p (s.erase a) := by
  simp only [extensionsOn,mem_filter,respects,cons_mem_orders,roots]
  constructor
  · rintro ⟨⟨ha,hw⟩,hp,hr⟩
    have he := (mem_orders.mp (cons_mem_orders.mpr ⟨ha,hw⟩)).2
    exact ⟨⟨ha,by simpa only [←he,List.mem_toFinset] using hp⟩,hw,hr⟩
  · rintro ⟨⟨ha,hp⟩,hw,hr⟩
    have he := (mem_orders.mp (cons_mem_orders.mpr ⟨ha,hw⟩)).2
    exact ⟨⟨ha,hw⟩,by simpa only [←he,List.mem_toFinset] using hp,hr⟩

theorem extension_heads (p : V → V) (s : Finset V) (hs : s.Nonempty) :
    extensionsOn p s = (roots p s).biUnion fun a => (extensionsOn p (s.erase a)).image (List.cons a) := by
  ext w
  cases w with
  | nil => simp [extensionsOn,mem_orders,hs.ne_empty,eq_comm]
  | cons a w => simp [cons_extension]

variable {K : Type*} [Field K]

def edgeDenom (p : V → V) (s : Finset V) (f : V → K) (x : K) : K :=
  ∏ i ∈ s, (f i - (if p i ∈ s then f (p i) else x))

def internalProduct (p : V → V) (s : Finset V) (f : V → K) : K :=
  ∏ i ∈ internal p s, (f i-f (p i))

theorem internal_disjoint (p : V → V) (s : Finset V) : Disjoint (internal p s) (roots p s) :=
  disjoint_left.mpr fun _ h g => (mem_filter.mp g).2 (mem_filter.mp h).2

theorem internal_union_roots (p : V → V) (s : Finset V) : internal p s ∪ roots p s = s := by
  ext i
  by_cases h : p i ∈ s <;> simp [internal,roots,h]

theorem denom_roots (p : V → V) (s : Finset V) (f : V → K) (x : K) :
    edgeDenom p s f x = internalProduct p s f * ∏ b ∈ roots p s, (f b-x) := by
  unfold edgeDenom internalProduct
  conv_lhs => arg 1; rw [←internal_union_roots p s]
  rw [prod_union (internal_disjoint p s)]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [if_pos (mem_filter.mp hi).2]
  · exact prod_congr rfl fun i hi => by rw [if_neg (mem_filter.mp hi).2]

theorem denom_remove (p : V → V) (s : Finset V) (f : V → K) (a : V) (ha : a ∈ roots p s) :
    edgeDenom p (s.erase a) f (f a) =
      internalProduct p s f * ∏ b ∈ (roots p s).erase a, (f b-f a) := by
  have he : s.erase a = internal p s ∪ (roots p s).erase a := by
    ext i
    by_cases hi : i=a
    · subst i
      simp [internal,(mem_filter.mp ha).2]
    · by_cases hp : p i ∈ s <;> simp [internal,roots,hi,hp]
  unfold edgeDenom internalProduct
  conv_lhs => arg 1; rw [he]
  rw [prod_union ((internal_disjoint p s).mono_right (erase_subset _ _))]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have hp := (mem_filter.mp hi).2
    by_cases heq : p i=a <;> simp [heq,hp]
  · refine prod_congr rfl fun i hi => ?_
    have hp := (mem_filter.mp (mem_erase.mp hi).2).2
    simp [hp]

theorem labeled_fractions (s : Finset V) (hn : s.Nonempty) (f : V → K) (hf : Function.Injective f)
    (x : K) (hx : ∀ a ∈ s, f a≠x) :
    (∑ a ∈ s, (f a-x)⁻¹ * (∏ b ∈ s.erase a, (f b-f a))⁻¹) = (∏ b ∈ s, (f b-x))⁻¹ := by
  classical
  have hx' : x ∉ s.image f := by rintro h; obtain ⟨a,ha,he⟩ := mem_image.mp h; exact hx a ha he
  have hh := root_partial_fractions (s.image f) (hn.image f) x hx'
  rw [sum_image hf.injOn,prod_image hf.injOn] at hh
  rw [←hh]
  refine sum_congr rfl fun a _ => ?_
  rw [← image_erase hf, prod_image hf.injOn]

/-- Greene's rational function for a rooted forest with an external root x. -/
theorem greene_forest (p : V → V) (s : Finset V) (hp : ∀ i ∈ s, p i < i)
    (f : V → K) (hf : Function.Injective f) (x : K) (hx : ∀ i ∈ s, f i≠x) :
    (∑ w ∈ extensionsOn p s, (gapsFrom x (w.map f))⁻¹) = (edgeDenom p s f x)⁻¹ := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    obtain rfl | hs := s.eq_empty_or_nonempty
    · have h : extensionsOn p ∅ = {[]} := by ext w; cases w <;> simp [extensionsOn,mem_orders,respects]
      simp [h,edgeDenom,gapsFrom]
    have hr : (roots p s).Nonempty := by
      let a := s.min' hs
      have ha : a ∈ s := min'_mem _ _
      exact ⟨a,mem_filter.mpr ⟨ha,fun h => (hp a ha).not_ge (min'_le _ _ h)⟩⟩
    rw [extension_heads p s hs,sum_biUnion]
    · calc
        _ = ∑ a ∈ roots p s, (f a-x)⁻¹ * (edgeDenom p (s.erase a) f (f a))⁻¹ := by
          refine sum_congr rfl fun a ha => ?_
          rw [sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
          simp only [List.map_cons,gapsFrom,mul_inv_rev,mul_comm _ (f a-x)⁻¹,←mul_sum]
          rw [ih _ (erase_ssubset (mem_filter.mp ha).1) (fun i hi => hp i (mem_erase.mp hi).2)
            (f a) (fun i hi he => (mem_erase.mp hi).1 (hf he))]
        _ = (internalProduct p s f)⁻¹ *
            ∑ a ∈ roots p s, (f a-x)⁻¹ * (∏ b ∈ (roots p s).erase a, (f b-f a))⁻¹ := by
          rw [mul_sum]
          refine sum_congr rfl fun a ha => ?_
          rw [denom_remove p s f a ha,mul_inv_rev]
          ring
        _ = _ := by
          rw [labeled_fractions _ hr f hf x (fun i hi => hx i (mem_filter.mp hi).1),denom_roots,mul_inv_rev,mul_comm]
    · intro a _ b _ hn
      apply disjoint_left.mpr
      rintro w hw hw'
      obtain ⟨u,_,rfl⟩ := mem_image.mp hw
      obtain ⟨v,_,he⟩ := mem_image.mp hw'
      exact hn (List.cons.inj he).1.symm

end TreeWronskian
