import PartitionFibers

open Finset Multiset

namespace CoprimeParts

def distinctParts {n : ℕ} (p : n.Partition) := p.parts.toFinset.card

private theorem card_le_sum_parts {n : ℕ} (p : n.Partition) : p.parts.card ≤ n := by
  have aux (m : Multiset ℕ) (h : ∀ i ∈ m, 0 < i) : m.card ≤ m.sum := by
    induction m using Multiset.induction with
    | empty => simp
    | cons a m ih =>
      have ha := h a (mem_cons_self ..)
      have hm := ih (fun i hi => h i (mem_cons_of_mem hi))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  exact (aux _ fun _ hi => p.parts_pos hi).trans_eq p.parts_sum

private abbrev Code (n H : ℕ) := Fin H → Fin (n+1) × Fin (n+1)

private noncomputable def code {n H : ℕ} (p : n.Partition) : Code n H := fun i =>
  if hi : i.val < distinctParts p then
    let k := p.parts.toFinset.orderIsoOfFin rfl ⟨i.val, hi⟩
    (⟨k.val, Nat.lt_succ_of_le (Nat.Partition.le_of_mem_parts (mem_toFinset.mp k.2))⟩,
     ⟨p.parts.count k.val, Nat.lt_succ_of_le ((count_le_card ..).trans (card_le_sum_parts p))⟩)
  else (0, 0)

private theorem code_has {n H : ℕ} (p : n.Partition) (hp : distinctParts p ≤ H)
    {x : ℕ} (hx : x ∈ p.parts) :
    ∃ i : Fin H, ((code p i).1 : ℕ) = x ∧ ((code p i).2 : ℕ) = p.parts.count x := by
  let k : p.parts.toFinset := ⟨x, mem_toFinset.mpr hx⟩
  let j := (p.parts.toFinset.orderIsoOfFin rfl).symm k
  let i : Fin H := ⟨j.val, j.isLt.trans_le hp⟩
  refine ⟨i, ?_⟩
  have hi : i.val < distinctParts p := j.isLt
  have he : p.parts.toFinset.orderIsoOfFin rfl ⟨i.val, hi⟩ = k :=
    (p.parts.toFinset.orderIsoOfFin rfl).apply_symm_apply k
  simp [code, hi, he, k]

private theorem code_valid {n H : ℕ} (p : n.Partition) (i : Fin H)
    (h : 0 < ((code p i).1 : ℕ)) :
    ((code p i).2 : ℕ) = p.parts.count ((code p i).1 : ℕ) := by
  by_cases hi : i.val < distinctParts p
  · simp [code, hi]
  · simp [code, hi] at h

private theorem code_injective {n H : ℕ} :
    Function.Injective (fun p : {p : n.Partition // distinctParts p ≤ H} => (code p.val : Code n H)) := by
  have aux {p q : n.Partition} (hp : distinctParts p ≤ H) (he : (code p : Code n H) = code q)
      {x : ℕ} (hx : x ∈ p.parts) : p.parts.count x = q.parts.count x := by
    obtain ⟨i, h1, h2⟩ := code_has p hp hx
    rw [he] at h1 h2
    have hv := code_valid q i (h1 ▸ p.parts_pos hx)
    rwa [h1, h2] at hv
  intro p q h
  apply Subtype.ext
  apply Nat.Partition.ext
  ext x
  by_cases hp : x ∈ p.val.parts
  · exact aux p.2 h hp
  by_cases hq : x ∈ q.val.parts
  · exact (aux q.2 h.symm hq).symm
  simp [count_eq_zero.mpr hp, count_eq_zero.mpr hq]

theorem few_distinct (n H : ℕ) :
    Fintype.card {p : n.Partition // distinctParts p ≤ H} ≤ ((n+1)^2)^H := by
  have h := Fintype.card_le_of_injective _ (@code_injective n H)
  simpa [Code, sq] using h

private abbrev Marked (n : ℕ) := Σ b : Base n, ↥b.val.parts.toFinset

/-- A marked part of size k is replaced by floor(k/2) twos and its parity in ones. -/
private def exchange {n : ℕ} (m : Marked n) : n.Partition := by
  let b := m.1.val
  let k := m.2.val
  have hk : k ∈ b.parts := mem_toFinset.mp m.2.2
  refine ⟨b.parts.erase k + replicate (k/2) 2 + replicate (k%2) 1, ?_, ?_⟩
  · intro i hi
    simp only [Multiset.mem_add, mem_replicate] at hi
    rcases hi with (h | h) | h
    · exact b.parts_pos (b.parts.erase_subset _ h)
    · omega
    · omega
  · have hs := (congrArg Multiset.sum (cons_erase hk)).trans b.parts_sum
    simp only [Multiset.sum_cons] at hs
    simp [Nat.mul_comm]
    omega

private theorem exchange_twos {n : ℕ} (m : Marked n) :
    twos (exchange m) = m.2.val / 2 := by
  have h : 2 ∉ m.1.val.parts.erase m.2.val := fun hx => m.1.2 (m.1.val.parts.erase_subset _ hx)
  simp [twos, exchange, count_replicate, count_eq_zero.mpr h]

private def taggedExchange {n : ℕ} (m : Marked n) : n.Partition × Fin 2 :=
  (exchange m, ⟨m.2.val % 2, Nat.mod_lt _ (by decide)⟩)

private theorem exchange_injective (n : ℕ) : Function.Injective (@taggedExchange n) := by
  rintro ⟨⟨p,hp⟩,⟨k,hk⟩⟩ ⟨⟨q,hq⟩,⟨l,hl⟩⟩ h
  have h2 := congrArg (fun z => twos z.1) h
  change twos (exchange _) = twos (exchange _) at h2
  rw [exchange_twos, exchange_twos] at h2
  have hm := congrArg (fun z => (z.2 : ℕ)) h
  change k % 2 = l % 2 at hm
  change k / 2 = l / 2 at h2
  obtain rfl : k = l := by omega
  have he := congrArg (fun z => z.1.parts) h
  change p.parts.erase k + _ + _ = q.parts.erase k + _ + _ at he
  have hr := add_right_cancel (add_right_cancel he)
  have he' := congrArg (k ::ₘ ·) hr
  rw [cons_erase (mem_toFinset.mp hk), cons_erase (mem_toFinset.mp hl)] at he'
  obtain rfl := Nat.Partition.ext he'
  rfl

theorem marked_bound (n : ℕ) : (∑ b : Base n, distinctParts b.val) ≤ 2 * partitions n := by
  have h := Fintype.card_le_of_injective _ (exchange_injective n)
  simpa only [Marked, Fintype.card_sigma, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    distinctParts, partitions, Nat.mul_comm] using h

/-- An inequality for all cutoffs H and all n. -/
theorem base_count_bound (n H : ℕ) :
    H * Fintype.card (Base n) ≤ H * ((n+1)^2)^H + 2 * partitions n := by
  classical
  let small := (univ : Finset (Base n)).filter (fun b => distinctParts b.val ≤ H)
  have hsmall : small.card ≤ ((n+1)^2)^H := by
    have h := Fintype.card_le_of_injective (fun b : ↥small =>
      (⟨b.val.val, (Finset.mem_filter.mp b.2).2⟩ : {p : n.Partition // distinctParts p ≤ H}))
      (by intro b c he; exact Subtype.ext (Subtype.ext (show b.val.val = c.val.val from congrArg (fun z : {p : n.Partition // distinctParts p ≤ H} => z.val) he)))
    exact (by simpa using h : small.card ≤ _).trans (few_distinct n H)
  calc
    _ = ∑ _b : Base n, H := by simp [Nat.mul_comm]
    _ ≤ ∑ b : Base n, ((if distinctParts b.val ≤ H then H else 0) + distinctParts b.val) := by
      apply Finset.sum_le_sum
      intro b _
      split_ifs <;> omega
    _ = H * small.card + ∑ b : Base n, distinctParts b.val := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [small, Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hsmall) (marked_bound n)

private def fromSubset {n m : ℕ} (hm : m*(m+1) ≤ n)
    (s : ↥(Finset.Ico 2 (m+2)).powerset) : n.Partition := by
  have hsub := Finset.mem_powerset.mp s.2
  have hc : s.val.card ≤ m := (Finset.card_le_card hsub).trans (by simp)
  have hs : s.val.val.sum ≤ n := calc
    s.val.val.sum = ∑ i ∈ s.val, i := by simp
    _ ≤ s.val.card * (m+1) := Finset.sum_le_card_nsmul _ _ _ fun i hi =>
      Nat.le_of_lt_succ (Finset.mem_Ico.mp (hsub hi)).2
    _ ≤ n := (Nat.mul_le_mul_right _ hc).trans hm
  refine ⟨s.val.val + replicate (n - s.val.val.sum) 1, ?_, ?_⟩
  rotate_left
  · simpa only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one] using
      (Nat.add_sub_of_le hs : s.val.val.sum + (n - s.val.val.sum) = n)
  intro i hi
  simp only [Multiset.mem_add, mem_replicate] at hi
  rcases hi with h | h
  · exact lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Ico.mp (hsub h)).1
  · omega

theorem many_partitions (n m : ℕ) (hm : m*(m+1) ≤ n) : 2^m ≤ partitions n := by
  have h := Fintype.card_le_of_injective (fromSubset hm) (by
    intro s t he
    apply Subtype.ext
    ext x
    by_cases hx : x = 1
    · subst x
      have he1 (u : ↥(Finset.Ico 2 (m+2)).powerset) : 1 ∉ u.val := by
        intro h
        have hh := (Finset.mem_Ico.mp (Finset.mem_powerset.mp u.2 h)).1
        omega
      simp [he1]
    · have he' := congrArg (fun p => x ∈ p.parts) he
      simpa [fromSubset, mem_replicate, hx, Ne.symm hx] using he')
  simpa [partitions] using h

end CoprimeParts
