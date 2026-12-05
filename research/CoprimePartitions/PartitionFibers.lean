import Mathlib

open Finset Multiset

namespace CoprimeParts

/-- The ordinary partition number. -/
noncomputable def partitions (n : ℕ) := Fintype.card n.Partition

/-- A102628, extended to zero using the same counting predicate. -/
noncomputable def coprimePartitions (n : ℕ) :=
  Fintype.card {p : n.Partition // n.Coprime p.parts.card}

abbrev Base (n : ℕ) := {p : n.Partition // 2 ∉ p.parts}

def core {n : ℕ} (p : n.Partition) := p.parts.filter (2 < ·)

def ones {n : ℕ} (p : n.Partition) := p.parts.count 1

def twos {n : ℕ} (p : n.Partition) := p.parts.count 2

private def joinParts (c : Multiset ℕ) (x y : ℕ) :=
  c + replicate x 1 + replicate y 2

private theorem split_parts {n : ℕ} (p : n.Partition) :
    joinParts (core p) (ones p) (twos p) = p.parts := by
  ext k
  by_cases hk : 2 < k
  · simp [joinParts, core, count_replicate, hk, show 1 ≠ k by omega,
      show 2 ≠ k by omega]
  interval_cases k <;> simp [joinParts, core, ones, twos, count_replicate,
    count_eq_zero.mpr (show 0 ∉ p.parts from fun h => (p.parts_pos h).false)]

private theorem mass {n : ℕ} (p : n.Partition) : (core p).sum + ones p + 2 * twos p = n := by
  simpa [joinParts, Nat.mul_comm] using (congrArg Multiset.sum (split_parts p)).trans p.parts_sum

private def make {n : ℕ} (p : n.Partition) (x y : ℕ) (h : (core p).sum + x + 2*y = n) :
    n.Partition where
  parts := joinParts (core p) x y
  parts_pos := by
    intro k hk
    simp only [joinParts, mem_add, core, Multiset.mem_filter, mem_replicate] at hk
    rcases hk with ((h | h) | h) <;> omega
  parts_sum := by simpa [joinParts, Nat.mul_comm] using h

@[simp] private theorem make_ones {n : ℕ} (p : n.Partition) (x y h) :
    ones (make p x y h) = x := by
  simp [ones, make, joinParts, core, count_replicate]

@[simp] private theorem make_twos {n : ℕ} (p : n.Partition) (x y h) :
    twos (make p x y h) = y := by
  simp [twos, make, joinParts, core, count_replicate]

@[simp] private theorem make_core {n : ℕ} (p : n.Partition) (x y h) :
    core (make p x y h) = core p := by
  ext k
  by_cases hk : 2 < k
  · simp [core, make, joinParts, count_replicate, hk,
      show 1 ≠ k by omega, show 2 ≠ k by omega]
  · simp [core, hk]

/-- Replace each two with two ones. -/
def base {n : ℕ} (p : n.Partition) : Base n :=
  ⟨make p (ones p + 2 * twos p) 0 (by have := mass p; omega),
   count_eq_zero.mp (make_twos ..)⟩

@[simp] theorem base_ones {n : ℕ} (p : n.Partition) :
    ones (base p).val = ones p + 2 * twos p := by simp [base]

@[simp] theorem base_core {n : ℕ} (p : n.Partition) : core (base p).val = core p := by simp [base]

private theorem base_zero {n : ℕ} (b : Base n) : twos b.val = 0 := count_eq_zero.mpr b.2

def width {n : ℕ} (b : Base n) := ones b.val / 2 + 1

def firstLength {n : ℕ} (b : Base n) := (core b.val).card + (ones b.val - ones b.val / 2)

/-- The index runs in order of increasing number of parts. -/
def member {n : ℕ} (b : Base n) (j : Fin (width b)) : n.Partition :=
  let k := ones b.val / 2 - j.val
  make b.val (ones b.val - 2*k) k (by
    have h := mass b.val
    rw [base_zero] at h
    omega)

@[simp] theorem member_core {n : ℕ} (b : Base n) (j : Fin (width b)) :
    core (member b j) = core b.val := by simp [member]

@[simp] theorem member_twos {n : ℕ} (b : Base n) (j : Fin (width b)) :
    twos (member b j) = ones b.val / 2 - j.val := by simp [member]

@[simp] theorem member_ones {n : ℕ} (b : Base n) (j : Fin (width b)) :
    ones (member b j) = ones b.val - 2 * (ones b.val / 2 - j.val) := by simp [member]

private theorem parts_ext {n : ℕ} {p q : n.Partition} (hc : core p = core q)
    (h1 : ones p = ones q) (h2 : twos p = twos q) : p = q := by
  apply Nat.Partition.ext
  rw [← split_parts p, ← split_parts q, hc, h1, h2]

@[simp] theorem base_member {n : ℕ} (b : Base n) (j : Fin (width b)) :
    base (member b j) = b := by
  apply Subtype.ext
  apply parts_ext
  · simp
  · simp only [base_ones, member_ones, member_twos]
    omega
  · rw [base_zero, base_zero]

private def index {n : ℕ} (p : n.Partition) : Fin (width (base p)) :=
  ⟨ones p / 2, by rw [width, base_ones]; omega⟩

@[simp] theorem member_index {n : ℕ} (p : n.Partition) :
    member (base p) (index p) = p := by
  apply parts_ext
  · simp
  · simp [index]; omega
  · simp [index]; omega

/-- An equivalence of actual mathlib partitions with the disjoint union of their fibers. -/
def fiberEquiv (n : ℕ) : n.Partition ≃ (Σ b : Base n, Fin (width b)) where
  toFun p := ⟨base p, index p⟩
  invFun t := member t.1 t.2
  left_inv := member_index
  right_inv := by
    rintro ⟨b,j⟩
    apply Sigma.ext (base_member b j)
    apply (Fin.heq_ext_iff (congrArg width (base_member b j))).2
    change ones (member b j) / 2 = j.val
    rw [member_ones]
    have hj := j.isLt
    unfold width at hj
    omega

theorem member_length {n : ℕ} (b : Base n) (j : Fin (width b)) :
    (member b j).parts.card = firstLength b + j.val := by
  simp only [member, make, joinParts, card_add, card_replicate, firstLength]
  have hj := j.isLt
  unfold width at hj
  omega

theorem firstLength_pos {n : ℕ} (hn : 0 < n) (b : Base n) : 0 < firstLength b := by
  have h := mass b.val
  rw [base_zero] at h
  by_contra! hz
  simp only [firstLength, Nat.le_zero] at hz
  have hc : (core b.val).card = 0 := by omega
  have hsum : (core b.val).sum = 0 := by rw [card_eq_zero.mp hc]; rfl
  omega

theorem count_bases {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (Base n) = partitions n - partitions (n - 2) := by
  rw [show Fintype.card (Base n) = Fintype.card n.Partition -
      Fintype.card {p : n.Partition // 2 ∈ p.parts} from Fintype.card_subtype_compl _]
  rw [Fintype.card_congr (Nat.Partition.partitionWithPartEquiv (by decide : 1 ≤ 2) hn)]
  rfl

end CoprimeParts
