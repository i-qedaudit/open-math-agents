import CycleClassification

namespace CycleFirstMultiples

open OMA.S_oeis_a401899 FibcycleTransfer FibcycleWords FibcycleStructure

noncomputable section

def comm (p q : G) := p*q*p⁻¹*q⁻¹

theorem trace_one : tr (1 : G) = 2 := by
  simp [tr]

theorem trace_conj (a g : G) : tr (a*g*a⁻¹) = tr g := by
  rw [tr_swap]
  congr 1
  group

theorem pair_invariant (r : ℝ) (m : ℕ) :
    tr (comm (pair r m).1 (pair r m).2) = 2 + r^2/4 := by
  induction m with
  | zero =>
    change tr (comm (edge 1 r) (edge (1/2) r)) = _
    simp only [comm, tr, val_mul, Matrix.SpecialLinearGroup.coe_inv]
    simp [edge, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    ring
  | succ m ih =>
    let p := (pair r m).1
    let q := (pair r m).2
    change tr (comm (q*p) p) = _
    rw [show comm (q*p) p = (comm p q)⁻¹ by unfold comm; group, tr_inv]
    exact ih

theorem trace_square (g : G) : tr (g^2) = tr g ^ 2 - 2 := by
  simpa [pow_two, trace_one] using tr_recurrence g (1:G)

theorem trace_cube (g : G) : tr (g^3) = tr (g^2)*tr g - tr g := by
  simpa [pow_succ] using tr_recurrence g g

/-- A word and its cyclic shift have equal trace. The trace of their quotient
excludes identity after one block, two identical blocks, or a third shifted block. -/
theorem three_prefixes (p q : G) (h : tr (comm p q) ≠ 2) :
    let a := q*p
    let b := p*q
    a ≠ 1 ∧ a^2 ≠ 1 ∧ b*a^2 ≠ 1 := by
  let a := q*p
  let b := p*q
  change a ≠ 1 ∧ a^2 ≠ 1 ∧ b*a^2 ≠ 1
  have shift : b = p*a*p⁻¹ := by dsimp [a,b]; group
  have hu : tr (b*a⁻¹) ≠ 2 := by
    convert h using 2
    dsimp [a,b,comm]
    group
  have ht : tr a = tr b := tr_swap q p
  have ne : a ≠ b := by
    intro he
    exact hu (by simp [he,trace_one])
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    exact ne (by simpa [ha] using shift.symm)
  · intro ha
    have hb : b^2 = 1 := by
      rw [shift, show (p*a*p⁻¹)^2 = p*(a^2)*p⁻¹ by simp [pow_two, mul_assoc], ha]
      simp
    have ts := trace_square a
    rw [ha,trace_one] at ts
    exact ne (same_square ht (by intro hz; rw [hz] at ts; norm_num at ts) (ha.trans hb.symm))
  · intro hab
    have hb : b = (a^2)⁻¹ := by
      calc b = (b*a^2)*(a^2)⁻¹ := by group
           _ = _ := by rw [hab,one_mul]
    have ts : tr a = tr (a^2) := by rw [ht, hb, tr_inv]
    apply hu
    rw [hb, show (a^2)⁻¹*a⁻¹ = (a^3)⁻¹ by group, tr_inv, trace_cube, ←ts]
    linarith [trace_square a]

private def blocks (j : Fin 3) (p q : List ℕ) : List ℕ :=
  match j with
  | 0 => p++q
  | 1 => (p++q)++(p++q)
  | 2 => ((p++q)++(p++q))++(q++p)

private theorem blocks_prefix (j : Fin 3) (p q : List ℕ) : blocks j p q <+: four p q := by
  fin_cases j
  · exact ⟨(p++q)++(q++p)++(q++p), by simp [blocks, four, List.append_assoc]⟩
  · exact ⟨(q++p)++(q++p), by simp [blocks, four, List.append_assoc]⟩
  · exact ⟨q++p, rfl⟩

private theorem read_blocks (j : Fin 3) (m : ℕ) :
    (List.range ((j.val+1)*Nat.fib (m+4))).map fibWord = blocks j (iter m [0]) (iter m [1,0]) := by
  have hp := read_prefix ((blocks_prefix j _ _).trans (four_prefix m))
  have len := block_len m
  rw [List.length_append] at len
  have hl : (blocks j (iter m [0]) (iter m [1,0])).length = (j.val+1)*Nat.fib (m+4) := by
    fin_cases j <;> simp [blocks] <;> omega
  rwa [hl] at hp

private theorem no_loop (j : Fin 3) (m : ℕ) (r : ℝ) :
    FibcycleSpectrum.raw ((j.val+1)*Nat.fib (m+4)) r ≠ 1 := by
  have hn : 3 ≤ (j.val+1)*Nat.fib (m+4) := by
    have h : 3 ≤ Nat.fib (m+4) := Nat.fib_mono (show 4 ≤ m+4 by omega)
    nlinarith [Nat.zero_le j.val]
  by_cases hr : r = 0
  · subst r
    intro h
    have key := (CycleExceptions.rational_repeats _ hn 0).mp (by simpa using h)
    norm_num at key
  let x := (pair r m).1
  let y := (pair r m).2
  let q := x*y
  have bad : tr (comm x q) ≠ 2 := by
    rw [show comm x q = x*comm x y*x⁻¹ by dsimp [comm,q]; group,trace_conj]
    change tr (comm (pair r m).1 (pair r m).2) ≠ 2
    rw [pair_invariant]
    nlinarith [sq_pos_of_ne_zero hr]
  obtain ⟨h₁,h₂,h₃⟩ := three_prefixes x q bad
  have ep : wordMat (edge 1 r) (edge (1/2) r) (iter m [0]) = x := by
    rw [word_iter]; simp [wordMat,x]
  have eq : wordMat (edge 1 r) (edge (1/2) r) (iter m [1,0]) = q := by
    rw [word_iter]; simp [wordMat,q,x,y]
  change FibcycleStructure.raw _ r ≠ (1 : Mat)
  rw [raw_words,read_blocks]
  intro hid
  have ident : wordMat (edge 1 r) (edge (1/2) r) (blocks j (iter m [0]) (iter m [1,0])) = 1 :=
    Subtype.ext hid
  fin_cases j
  · exact h₁ (by simpa only [blocks,word_append,ep,eq] using ident)
  · exact h₂ (by simpa only [blocks,word_append,ep,eq,pow_two] using ident)
  · exact h₃ (by simpa only [blocks,word_append,ep,eq,pow_two] using ident)

private theorem simple_multiples (k : ℕ) (hk : 4 ≤ k) (j : Fin 3) :
    a ((j.val+1)*Nat.fib k) = (j.val+1)*Nat.fib k := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  rw [show k=m+4 by omega]
  have small : 3 ≤ Nat.fib (m+4) := Nat.fib_mono (show 4 ≤ m+4 by omega)
  have hn : 3 ≤ (j.val+1)*Nat.fib (m+4) := by nlinarith [Nat.zero_le j.val]
  have empty : {r : ℝ | FibcycleSpectrum.raw ((j.val+1)*Nat.fib (m+4)) r = 1} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun r => no_loop j m r)
  simpa [empty] using FibcycleSpectrum.periodic_count _ hn

/-- At the first three positive multiples of each Fibonacci length, every eigenvalue is simple. -/
theorem first_three (k : ℕ) (hk : 4 ≤ k) (d : ℕ) (hd : 1 ≤ d) (hD : d ≤ 3) :
    a (d * Nat.fib k) = d * Nat.fib k := by
  let j : Fin 3 := ⟨d-1, by omega⟩
  simpa only [show j.val+1 = d by dsimp [j]; omega] using simple_multiples k hk j

end
end CycleFirstMultiples
