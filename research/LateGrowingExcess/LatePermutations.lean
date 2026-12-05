import UniformRatio

namespace LateGrowing

open Finset

noncomputable section

def labels (m : ℕ) : List ℤ := (List.range m).map (fun i : ℕ => (i:ℤ)+1)

def center (m : ℕ) (x : ℤ) : ℤ := (m:ℤ)+1-2*x

def alphabet (m : ℕ) : Finset ℤ := ((labels m).map (center m)).toFinset

def Late (m : ℕ) (w : List ℤ) : Prop := ∀ k ≤ w.length, 2*height w k ≤ (k:ℤ)*((m:ℤ)+1)

def lateWords (m : ℕ) : Finset (List ℤ) := by
  classical exact (labels m).permutations.toFinset.filter (Late m)

def a (m : ℕ) : ℕ := (lateWords m).card

theorem center_injective (m : ℕ) : Function.Injective (center m) := by
  intro x y he
  unfold center at he
  omega

theorem centered_covers (m : ℕ) : Covers (alphabet m) ((labels m).map (center m)) := by
  refine ⟨List.Nodup.map (center_injective m) (List.Nodup.map (f := fun i : ℕ => (i:ℤ)+1) ?_ List.nodup_range), rfl⟩
  intro x y h
  change (x:ℤ)+1 = (y:ℤ)+1 at h
  omega

@[simp] theorem card_alphabet (m : ℕ) : (alphabet m).card = m := by
  rw [← (centered_covers m).length_eq]
  simp [labels]

theorem sum_center (m : ℕ) (w : List ℤ) :
    (w.map (center m)).sum = (w.length:ℤ)*((m:ℤ)+1)-2*w.sum := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih, center]; ring

theorem labels_sum (m : ℕ) : 2*(labels m).sum = (m:ℤ)*((m:ℤ)+1) := by
  induction m with
  | zero => simp [labels]
  | succ m ih =>
    have h : labels (m+1) = labels m ++ [(m:ℤ)+1] := by simp [labels, List.range_succ]
    rw [h, List.sum_append]
    simp only [List.sum_singleton, Nat.cast_add, Nat.cast_one]
    linarith

@[simp] theorem total_alphabet (m : ℕ) : total (alphabet m) = 0 := by
  rw [← (centered_covers m).sum_eq, sum_center, labels_sum]
  simp [labels]

theorem late_iff_weak (m : ℕ) (w : List ℤ) : Late m w ↔ Weak (w.map (center m)) := by
  have h (k : ℕ) (hk : k ≤ w.length) :
      height (w.map (center m)) k = (k:ℤ)*((m:ℤ)+1)-2*height w k := by
    rw [height, ← List.map_take, sum_center]
    simp [height, Nat.min_eq_left hk]
  simp only [Late, Weak, List.length_map]
  constructor
  · intro hl k hk
    rw [h k hk]
    linarith [hl k hk]
  · intro hw k hk
    have hh := hw k hk
    rw [h k hk] at hh
    linarith

theorem late_count (m : ℕ) : a m = countWeak (alphabet m) := by
  classical
  have hbase := centered_covers m
  have mem_cover (w : List ℤ) : Covers (alphabet m) w ↔ w ∈ ((labels m).map (center m)).permutations := by
    rw [List.mem_permutations]
    exact ⟨fun h => List.perm_of_nodup_nodup_toFinset_eq h.1 hbase.1 h.2,
      fun h => hbase.perm h.symm⟩
  have he : (lateWords m).image (List.map (center m)) = weakWords (alphabet m) := by
    ext v
    simp only [Finset.mem_image, lateWords, Finset.mem_filter, List.mem_toFinset,
      mem_weakWords, mem_cover, ← List.map_permutations, List.mem_map]
    constructor
    · rintro ⟨u, ⟨hu, hl⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, (late_iff_weak ..).mp hl⟩
    · rintro ⟨⟨u, hu, rfl⟩, hw⟩
      exact ⟨u, ⟨hu, (late_iff_weak ..).mpr hw⟩, rfl⟩
  rw [a, countWeak, ← he, Finset.card_image_of_injective _ (List.map_injective_iff.mpr (center_injective m))]

theorem normalized_count (m : ℕ) : ratio (alphabet m) = (a m : ℝ)/(m-1).factorial := by
  simp [ratio, late_count]

end

end LateGrowing
