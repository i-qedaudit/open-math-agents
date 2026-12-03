import OMAStatements.S_oeis_a252486

-- Credit: @i-qedaudit
-- The finite interval and the large-integer Fourier integral specialize the
-- 1940 argument of S. S. Pillai, DOI 10.1007/BF03170721, Lemmas 17–18.
-- The orthogonality calculation generalizes @JohannesDav's seventh-power
-- calculation in PR 166322. The earlier sixth-power reduction is PR 116040.

namespace OMA.R_oeis_a252486_R2

open MeasureTheory AddCircle OMA.S_oeis_a252486

/-- The effective finite interval, including the sharp lower endpoint. -/
def H1 : Prop := ∀ N : ℕ, 704 ≤ N → N ≤ 2^10000 →
  ∃ xs : List ℕ, xs.length ≤ 63 ∧ (∀ b ∈ xs, 0 < b) ∧ (xs.map (· ^ 6)).sum = N

/-- Positivity of the integral in Pillai's Lemma 17, with 19 ordinary
variables and two sums over the distinct integers obtainable with 22 terms. -/
def H2 : Prop := by
  classical
  exact ∀ N : ℕ, 2^10000 ≤ N → ∃ P : ℕ,
    let V := (Finset.range (N/4+1)).filter (fun u => ∃ xs : List ℕ,
      xs.length ≤ 22 ∧ (∀ b ∈ xs, 0 < b) ∧ (xs.map (· ^ 6)).sum = u)
    0 < (∫ t in (0:ℝ)..1, fourier (-(N:ℤ)) (t : AddCircle (1:ℝ)) *
      ((∑ b ∈ Finset.Icc 1 P, fourier ((b:ℤ)^6) (t : AddCircle (1:ℝ)))^19 *
       (∑ u ∈ V, fourier (u:ℤ) (t : AddCircle (1:ℝ)))^2)).re

theorem fourier_sum {ι : Type*} (I : Finset ι) (f : ι → ℤ) (t : AddCircle (1:ℝ)) :
    fourier (∑ i ∈ I, f i) t = ∏ i ∈ I, fourier (f i) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, fourier_add, ih]

/-- Fourier orthogonality counts the ordered choices in the exponential sums. -/
private theorem mixed_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Finset ℕ) (w : ι → ℕ → ℕ) (N : ℕ) :
    (∫ t in (0:ℝ)..1, fourier (-(N:ℤ)) (t : AddCircle (1:ℝ)) *
       ∏ i, ∑ x ∈ R i, fourier (w i x : ℤ) (t : AddCircle (1:ℝ))) =
      (((Fintype.piFinset R).filter (fun x => ∑ i, w i (x i) = N)).card : ℂ) := by
  classical
  let F (t : AddCircle (1:ℝ)) := ∏ i, ∑ x ∈ R i, fourier (w i x : ℤ) t
  let freq (x : ι → ℕ) : ℤ := (∑ i, w i (x i) : ℕ)
  have expand : F = ∑ x ∈ Fintype.piFinset R, (fourier (freq x) : AddCircle (1:ℝ) → ℂ) := by
    funext t
    dsimp only [F]
    rw [Finset.prod_univ_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro x _
    simp only [freq, Nat.cast_sum]
    exact (fourier_sum Finset.univ _ _).symm
  have coeff : fourierCoeff (T := 1) F (N : ℤ) =
      (((Fintype.piFinset R).filter (fun x => ∑ i, w i (x i) = N)).card : ℂ) := by
    rw [expand, fourierCoeff.sum]
    · simp only [Finset.sum_apply, fourierCoeff_fourier, Pi.single_apply]
      simp [freq, eq_comm, -Nat.cast_sum]
    · intro y _
      exact (fourier (freq y)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at coeff
  simpa only [F, div_one, one_smul, zero_add, smul_eq_mul] using coeff

private theorem sum_representations {A : ℕ → ℕ → Prop} (zero : A 0 0)
    (add : ∀ {a b x y}, A a x → A b y → A (a+b) (x+y))
    {ι : Type*} (I : Finset ι) (budget value : ι → ℕ)
    (h : ∀ i ∈ I, A (budget i) (value i)) :
    A (∑ i ∈ I, budget i) (∑ i ∈ I, value i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zero
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

set_option maxHeartbeats 1500000 in
private theorem large_cover (h : H2) (N : ℕ) (hN : 2^10000 ≤ N) :
    ∃ xs : List ℕ, xs.length ≤ 63 ∧ (∀ b ∈ xs, 0 < b) ∧ (xs.map (· ^ 6)).sum = N := by
  classical
  let Rep (s m : ℕ) := ∃ xs : List ℕ,
    xs.length ≤ s ∧ (∀ b ∈ xs, 0 < b) ∧ (xs.map (· ^ 6)).sum = m
  let V := (Finset.range (N/4+1)).filter (Rep 22)
  have add {a b x y : ℕ} (hx : Rep a x) (hy : Rep b y) : Rep (a+b) (x+y) := by
    obtain ⟨xs,hx,px,sx⟩ := hx
    obtain ⟨ys,hy,py,sy⟩ := hy
    exact ⟨xs++ys, by simpa using Nat.add_le_add hx hy,
      fun z hz => (List.mem_append.mp hz).elim (px z) (py z), by simp [sx,sy]⟩
  obtain ⟨P,hpos⟩ := h N hN
  change 0 < (∫ t in (0:ℝ)..1, fourier (-(N:ℤ)) (t : AddCircle (1:ℝ)) *
      ((∑ b ∈ Finset.Icc 1 P, fourier ((b:ℤ)^6) (t : AddCircle (1:ℝ)))^19 *
       (∑ u ∈ V, fourier (u:ℤ) (t : AddCircle (1:ℝ)))^2)).re at hpos
  let R : (Fin 19 ⊕ Fin 2) → Finset ℕ :=
    Sum.elim (fun _ => Finset.Icc 1 P) (fun _ => V)
  let w : (Fin 19 ⊕ Fin 2) → ℕ → ℕ := Sum.elim (fun _ b => b^6) (fun _ u => u)
  let budget : (Fin 19 ⊕ Fin 2) → ℕ := Sum.elim (fun _ => 1) (fun _ => 22)
  have hc := mixed_count R w N
  simp only [Fintype.prod_sum_type, R, w, Sum.elim_inl, Sum.elim_inr, Nat.cast_pow,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  rw [hc] at hpos
  simp only [Complex.natCast_re, Nat.cast_pos, Finset.card_pos] at hpos
  obtain ⟨f,hf⟩ := hpos
  obtain ⟨hR,he⟩ := Finset.mem_filter.mp hf
  change f ∈ Fintype.piFinset R at hR
  change ∑ i, w i (f i) = N at he
  have hin := Fintype.mem_piFinset.mp hR
  have each (i : Fin 19 ⊕ Fin 2) : Rep (budget i) (w i (f i)) := by
    cases i with
    | inl i =>
      have hb : f (.inl i) ∈ Finset.Icc 1 P := hin (.inl i)
      exact ⟨[f (.inl i)], by simp [budget], by simpa using (show 0 < f (.inl i) from (Finset.mem_Icc.mp hb).1), by simp [w]⟩
    | inr j =>
      have ha : f (.inr j) ∈ V := hin (.inr j)
      change Rep 22 (f (.inr j))
      exact (Finset.mem_filter.mp ha).2
  have h := sum_representations (A := Rep) ⟨[], by simp, by simp, by simp⟩ (@add) Finset.univ budget (fun i => w i (f i)) (fun i _ => each i)
  have count : ∑ i, budget i = 63 := by simp [budget, Fintype.sum_sum_type]
  simpa only [count, he] using h

private theorem at_two : a 2 = 64 := by
  have ne : {k : ℕ | ∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < 2) ∧
      ∑ i, (f i)^6 = 2^6}.Nonempty := ⟨64, fun _ => 1, by simp, by simp⟩
  obtain ⟨f, hf, hs⟩ := Nat.sInf_mem ne
  have ones : ∀ i, f i = 1 := fun i => by have := hf i; omega
  simpa [ones, a] using hs

private theorem from_remainder {n : ℕ} (hn : 2 ≤ n) (hr : ∃ xs : List ℕ, xs.length ≤ 63 ∧ (∀ b ∈ xs, 0 < b) ∧ (xs.map (· ^ 6)).sum = n^6-1) :
    a n ≤ a 2 := by
  obtain ⟨xs, hlen, hpos, hsum⟩ := hr
  let ys := 1 :: xs
  have hn6 : 0 < n^6 := pow_pos (by omega) _
  have hy : ∀ b ∈ ys, 0 < b ∧ b < n := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · omega
    · refine ⟨hpos b h, ?_⟩
      have ble : b^6 ≤ (xs.map (· ^ 6)).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨b,h,rfl⟩)
      by_contra! bad
      have := Nat.pow_le_pow_left bad 6
      omega
  rw [at_two]
  apply le_trans (Nat.sInf_le (m := ys.length) (s := {k : ℕ | ∃ f : Fin k → ℕ,
    (∀ i, 0 < f i ∧ f i < n) ∧ ∑ i, (f i)^6 = n^6}) ?_) (by dsimp [ys]; omega)
  refine ⟨ys.get, fun i => hy _ (ys.get_mem i), ?_⟩
  change (∑ i, ((· ^ 6) ∘ ys.get) i) = n^6
  rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]
  simp [ys, hsum]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252486.main := by
  intro finite analytic n hn
  by_cases h : n = 2
  · subst n; rfl
  apply from_remainder hn
  by_cases hlarge : 2^10000 ≤ n^6-1
  · exact large_cover analytic _ hlarge
  · apply finite
    · have := Nat.pow_le_pow_left (show 3 ≤ n by omega) 6
      omega
    · exact le_of_lt (lt_of_not_ge hlarge)

end OMA.R_oeis_a252486_R2
