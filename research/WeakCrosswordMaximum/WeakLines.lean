import Mathlib

/-! Clue starts for binary lines whose white runs have length at least three. -/
namespace WeakLines
open Finset

abbrev Line := ℕ → Bool

def starts (n : ℕ) (w : Line) : Finset ℕ :=
  (range n).filter fun s => w s = true ∧ (s = 0 ∨ w (s - 1) = false)

def count (n : ℕ) (w : Line) : ℕ := (starts n w).card

def Three (n : ℕ) (w : Line) : Prop :=
  ∀ s ∈ starts n w, s + 2 < n ∧ ∀ i, s ≤ i → i ≤ s + 2 → w i = true


def size (m : ℕ) : ℕ := 4*m-1

def special (m : ℕ) : Finset ℕ :=
  (range (size m)).filter fun i => i % 4 = 3

def ordinary (m : ℕ) : Finset ℕ := range (size m) \ special m

def whites (n : ℕ) (w : Line) : Finset ℕ := (range n).filter fun i => w i = true

def blacks (n : ℕ) (w : Line) : Finset ℕ := (range n).filter fun i => w i = false

def deficit (m : ℕ) (w : Line) : ℕ := m - count (size m) w

theorem mem_starts {n s : ℕ} {w : Line} :
    s ∈ starts n w ↔ s < n ∧ w s = true ∧ (s = 0 ∨ w (s - 1) = false) := by
  simp [starts]

theorem periodic_sum (f : ℕ → ℕ) (m k : ℕ) :
    (∑ i ∈ range (4 * m + k), f (i % 4)) =
      m * (∑ i ∈ range 4, f (i % 4)) + ∑ i ∈ range k, f (i % 4) := by
  have shift (a i : ℕ) : (4 * a + i) % 4 = i % 4 := by omega
  have chunks (a : ℕ) : (∑ i ∈ range (4 * a), f (i % 4)) =
      a * (∑ i ∈ range 4, f (i % 4)) := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul a]; simp only [shift]
  rw [sum_range_add, chunks]
  simp only [shift]


theorem mem_special {m i : ℕ} : i ∈ special m ↔ i < size m ∧ i % 4 = 3 := by simp [special]

theorem mem_ordinary {m i : ℕ} : i ∈ ordinary m ↔ i < size m ∧ i % 4 ≠ 3 := by
  simp [ordinary, special]
  tauto

theorem special_card {m : ℕ} (hm : 1 ≤ m) : (special m).card = m-1 := by
  let f (i : ℕ) := if i = 3 then 1 else 0
  have block : (∑ i ∈ range 4, f (i%4)) = 1 := by decide
  have tail : (∑ i ∈ range 3, f (i%4)) = 0 := by decide
  have h := periodic_sum f (m-1) 3
  rw [block,tail,Nat.mul_one,Nat.add_zero] at h
  have eq : size m = 4*(m-1)+3 := by unfold size; omega
  simpa only [special, eq, card_filter, f, Nat.add_zero] using h

theorem ordinary_card {m : ℕ} (hm : 1 ≤ m) : (ordinary m).card = 3*m := by
  have h := card_sdiff_add_card_eq_card (filter_subset (fun i : ℕ => i%4=3) (range (size m)))
  change (ordinary m).card + (special m).card = _ at h
  rw [special_card hm,card_range] at h
  unfold size at h
  omega

theorem color_partition (n : ℕ) (w : Line) : (whites n w).card + (blacks n w).card = n := by
  simpa only [whites,blacks,Bool.not_eq_true,card_range] using
    (card_filter_add_card_filter_not (s:=range n) (fun i => w i=true))

theorem spaced {n : ℕ} {w : Line} (full : Three n w) {i j : ℕ}
    (hi : i ∈ starts n w) (hj : j ∈ starts n w) (lt : i < j) : i + 4 ≤ j := by
  obtain ⟨_, _, zero | black⟩ := mem_starts.mp hj
  · omega
  · by_contra! near
    have white := (full i hi).2 (j - 1) (by omega) (by omega)
    simp [black] at white

theorem positions {n : ℕ} {w : Line} (full : Three n w) :
    ∃ f : ℕ → ℕ, ∀ j < count n w, f j ∈ starts n w ∧
      f 0 + 4 * j ≤ f j ∧ f j + 4 * (count n w - 1 - j) + 3 ≤ n := by
  let c := count n w
  let ord := (starts n w).orderEmbOfFin (k := c) rfl
  let f (i : ℕ) := if h : i < c then ord ⟨i,h⟩ else 0
  have at_index (i : ℕ) (h : i < c) : f i = ord ⟨i,h⟩ := dif_pos h
  have mem (i : ℕ) (h : i < c) : f i ∈ starts n w := by
    rw [at_index i h]
    exact (starts n w).orderEmbOfFin_mem rfl _
  have gap (i : ℕ) (h : i + 1 < c) : f i + 4 ≤ f (i + 1) := by
    have h₀ : i < c := by omega
    apply spaced full (mem i h₀) (mem (i + 1) h)
    rw [at_index i h₀, at_index (i + 1) h]
    exact ord.strictMono (show (⟨i,h₀⟩ : Fin c) < ⟨i + 1,h⟩ from by simp)
  have travel (j k : ℕ) (h : j + k < c) : f j + 4 * k ≤ f (j + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have old := ih (by omega)
      have next := gap (j + k) (by omega)
      change _ ≤ f (j + k + 1)
      omega
  refine ⟨f, ?_⟩
  intro j hj
  change j < c at hj
  have first := travel 0 j (by omega)
  simp only [Nat.zero_add] at first
  let k := c - 1 - j
  have last : j + k = c - 1 := by dsimp [k]; omega
  have tail := travel j k (by omega)
  rw [last] at tail
  have within := (full (f (c - 1)) (mem _ (by omega))).1
  refine ⟨mem j hj, by omega, ?_⟩
  change f j + 4 * k + 3 ≤ n
  omega


theorem count_le {m : ℕ} {w : Line} (full : Three (size m) w) : count (size m) w ≤ m := by
  by_contra! bad
  obtain ⟨f,pos⟩ := positions full
  obtain ⟨_,_,bound⟩ := pos 0 (by omega)
  have dim : size m = 4*m-1 := rfl
  omega

theorem maximal_color {m i : ℕ} {w : Line} (hi : i < size m)
    (full : Three (size m) w) (maximal : count (size m) w = m) :
    w i = decide (i % 4 ≠ 3) := by
  obtain ⟨f,pos⟩ := positions full
  have dim : size m = 4*m-1 := rfl
  have place (j : ℕ) (hj : j < m) : f j = 4*j ∧ f j ∈ starts (size m) w := by
    obtain ⟨mem,lo,up⟩ := pos j (by omega)
    rw [maximal] at up
    exact ⟨by omega,mem⟩
  by_cases mark : i%4=3
  · have hj : i/4+1 < m := by omega
    obtain ⟨eq,mem⟩ := place _ hj
    obtain ⟨_,_,zero|black⟩ := mem_starts.mp mem
    · omega
    · rw [show f (i/4+1)-1=i by omega] at black
      simpa [mark] using black
  · obtain ⟨eq,mem⟩ := place (i/4) (by omega)
    simpa [mark] using (full _ mem).2 i (by omega) (by omega)

end WeakLines
