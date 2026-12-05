import DigitMarks
import OMAStatements.S_oeis_a293929

/-!
# A covering of the initial decimal columns

The source lists the partition blocks from most to least significant. Each
block starts at the column given by the total length of the blocks to its
right. After addition a mark moves up only through carries.
-/

namespace DecimalCollapse

open OMA.S_oeis_a293929

private def raw (bs : List (List ℕ)) : Marks := (bs.map fun b => marks b.reverse).sum

private def offsets : List (List ℕ) → List ℕ
  | [] => []
  | _ :: bs => bs.flatten.length :: offsets bs

private theorem offsets_length (bs : List (List ℕ)) : (offsets bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [offsets, ih]

private theorem raw_value (bs : List (List ℕ)) :
    value (raw bs) = (bs.map fun b => Nat.ofDigits 10 b.reverse).sum := by
  induction bs with
  | nil => simp [raw]
  | cons b bs ih => simpa [raw] using ih

private theorem raw_card (bs : List (List ℕ)) :
    (raw bs).card = (marks bs.flatten.reverse).card := by
  induction bs with
  | nil => simp [raw, marks]
  | cons b bs ih =>
    change (marks b.reverse + raw bs).card = _
    simp [marks_append, ih, Nat.add_comm]

private theorem origin (bs : List (List ℕ)) (e : ℕ) (he : e ∈ marks bs.flatten.reverse) :
    ∃ a ∈ offsets bs, ∃ p ∈ raw bs, e = a + p := by
  induction bs with
  | nil => simp [marks] at he
  | cons b bs ih =>
    simp only [List.flatten_cons, List.reverse_append, marks_append, Multiset.mem_add,
      List.length_reverse] at he
    rcases he with ht | hb
    · obtain ⟨a, ha, p, hp, h⟩ := ih ht
      exact ⟨a, List.mem_cons_of_mem _ ha, p, Multiset.mem_add.mpr (.inr hp), h⟩
    · obtain ⟨p, hp, heq⟩ := Multiset.mem_map.mp hb
      exact ⟨bs.flatten.length, List.mem_cons_self, p, Multiset.mem_add.mpr (.inl hp), heq.symm⟩

/-- One partition produces at most `k+1` possible downward translations.
The digit sum pays for every upward carry. -/
theorem step_cover {x y k : ℕ} (h : Step x y k) :
    ∃ A : Finset ℕ, A.card ≤ k + 1 ∧ (columns y).card ≤ (columns x).card ∧
    ∀ e ∈ columns x, ∃ a ∈ A, ∃ f ∈ columns y,
      e ≤ a + f ∧ 9 * (a + f - e) + (columns y).card ≤ (columns x).card := by
  obtain ⟨_, bs, hbs, _, hlen, hy⟩ := h
  have hx : marks bs.flatten.reverse = columns x := by simp [hbs, columns]
  have hrc : (raw bs).card = (columns x).card := (raw_card _).trans (congrArg Multiset.card hx)
  have hrv : value (raw bs) = y := (raw_value _).trans hy.symm
  obtain ⟨hn, hm⟩ := normalize (raw bs)
  rw [hrc, hrv] at hm hn
  refine ⟨(offsets bs).toFinset, (List.toFinset_card_le _).trans ?_, hn, ?_⟩
  · rw [offsets_length, hlen]
  · intro e he
    obtain ⟨a, ha, p, hp, rfl⟩ := origin bs e (hx.symm ▸ he)
    obtain ⟨f, hf, hpf, hdist⟩ := hm p hp
    exact ⟨a, List.mem_toFinset.mpr ha, f, hf, by omega, by omega⟩

private theorem only_units {x e : ℕ} (hx : x < 10) (he : e ∈ columns x) : e = 0 := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem he
  have hv := value_columns x
  rw [hs, value_cons] at hv
  cases e with
  | zero => rfl
  | succ e =>
    have hp : 0 < 10 ^ e := by positivity
    rw [pow_succ] at hv
    omega

/-- A trajectory using `m` signs covers the occupied columns of the input by
at most `2 ^ m` intervals. An interval has width at most one ninth of the
initial digit sum. -/
theorem trajectory_cover (r : ℕ) (z k : ℕ → ℕ) (hz : z r < 10)
    (hs : ∀ i < r, Step (z i) (z (i+1)) (k i)) :
    ∃ C : Finset ℕ, C.card ≤ 2 ^ (∑ i ∈ Finset.range r, k i) ∧
      ∀ e ∈ columns (z 0), ∃ c ∈ C, e ≤ c ∧ 9 * (c-e) ≤ (columns (z 0)).card := by
  induction r generalizing z k with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    intro e he
    obtain rfl := only_units hz he
    exact ⟨0, by simp, le_rfl, by simp⟩
  | succ r ih =>
    obtain ⟨A, hA, _, ha⟩ := step_cover (hs 0 (by omega))
    obtain ⟨B, hB, hb⟩ := ih (fun i => z (i+1)) (fun i => k (i+1)) hz
      (fun i hi => hs (i+1) (by omega))
    let C := (A ×ˢ B).image (fun ab : ℕ × ℕ => ab.1 + ab.2)
    refine ⟨C, ?_, ?_⟩
    · have hk : k 0 + 1 ≤ 2 ^ k 0 := Nat.lt_two_pow_self
      calc C.card ≤ (A ×ˢ B).card := Finset.card_image_le
        _ = A.card * B.card := Finset.card_product _ _
        _ ≤ 2 ^ k 0 * 2 ^ (∑ i ∈ Finset.range r, k (i+1)) :=
          Nat.mul_le_mul (hA.trans hk) hB
        _ = _ := by rw [← pow_add, Finset.sum_range_succ']; congr 1; omega
    · intro e he
      obtain ⟨a, ham, f, hf, hef, hdist⟩ := ha e he
      obtain ⟨b, hbm, hfb, hdist'⟩ := hb f hf
      change 9 * (b-f) ≤ (columns (z (0+1))).card at hdist'
      have hm : a + b ∈ C := Finset.mem_image.mpr
        ⟨(a,b), Finset.mem_product.mpr ⟨ham, hbm⟩, rfl⟩
      exact ⟨a+b, hm, by omega, by omega⟩

theorem collapse_cover {x m : ℕ} (h : CollapsesWith x m) :
    ∃ C : Finset ℕ, C.card ≤ 2 ^ m ∧
      ∀ e ∈ columns x, ∃ c ∈ C, e ≤ c ∧ 9 * (c-e) ≤ (columns x).card := by
  obtain ⟨r, z, k, hx, hz, hs, hm⟩ := h
  obtain ⟨C, hc, he⟩ := trajectory_cover r z k hz hs
  rw [hx] at he
  exact ⟨C, hc.trans (Nat.pow_le_pow_right (by decide) hm), he⟩

end DecimalCollapse
