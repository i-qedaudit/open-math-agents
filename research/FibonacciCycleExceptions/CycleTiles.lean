import CycleSource
import CycleArithmetic

namespace CycleExceptions

open OMA.S_oeis_a401899 FibcycleWords

def tile (k : ℕ) (b : Bool) := if b then fibStr (k+1) else fibStr k

def expand (k : ℕ) (bs : List Bool) := bs.flatMap (tile k)

def encoding : ℕ → List Bool
  | 0 => [false]
  | 1 => [true]
  | j+2 => encoding (j+1) ++ encoding j

theorem tiled (k : ℕ) (j : ℕ) : expand k (encoding j) = fibStr (k+j) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [encoding, expand, tile]
  | one => simp [encoding, expand, tile]
  | more j h h' =>
    change expand k (encoding (j+1)++encoding j) = fibStr (k+j+1) ++ fibStr (k+j)
    rw [expand, List.flatMap_append,←expand,←expand, h', h, Nat.add_assoc]

theorem expand_length (k cap : ℕ) (hm : ∀ b, (tile k b).length ≤ cap) (bs : List Bool) :
    (expand k bs).length ≤ bs.length*cap := by
  induction bs with
  | nil => simp [expand]
  | cons b bs ih =>
    change ((tile k b)++expand k bs).length ≤ (bs.length+1)*cap
    rw [List.length_append, Nat.add_mul, one_mul]
    have := hm b
    omega

theorem take_tiles (k : ℕ) (cs : List Bool) (n : ℕ) :
    ∃ bs : List Bool, ∃ b : Bool, ∃ t < (tile k b).length,
      (expand k cs).take n = expand k bs ++ (tile k b).take t := by
  induction cs generalizing n with
  | nil =>
    refine ⟨[], false, 0,?_, by simp [expand]⟩
    simpa [tile] using (Nat.zero_le k).trans_lt (length_lower k)
  | cons c cs ih =>
    change ∃ bs b, ∃ t < (tile k b).length,
      ((tile k c)++expand k cs).take n = expand k bs ++ (tile k b).take t
    by_cases hn : n < (tile k c).length
    · exact ⟨[], c, n, hn, by simpa [expand] using
        (List.take_append_of_le_length (l₂:=expand k cs) hn.le)⟩
    · obtain ⟨bs, b, t, ht, h⟩ := ih (n-(tile k c).length)
      refine ⟨c::bs, b, t, ht,?_⟩
      rw [List.take_append, List.take_of_length_le (by omega), h]
      simp [expand, List.append_assoc]

def fibPrefix (n : ℕ) := (List.range n).map fibWord

@[simp] theorem length_prefix (n : ℕ) : (fibPrefix n).length = n := by simp [fibPrefix]

theorem prefix_decomposition (k n : ℕ) :
    ∃ bs : List Bool, ∃ b : Bool, ∃ t < (tile k b).length,
      fibPrefix n = expand k bs ++ (tile k b).take t := by
  obtain ⟨bs, b, t, ht, h⟩ := take_tiles k (encoding n) n
  rw [tiled] at h
  have len : n ≤ (fibStr (k+n)).length := by have := length_lower (k+n); omega
  have key := read_prefix (List.take_prefix n (fibStr (k+n)))
  rw [List.length_take_of_le len] at key
  exact ⟨bs, b, t, ht, key.trans h⟩

theorem tile_count (k cap n : ℕ) (hm : ∀ b, (tile k b).length ≤ cap)
    (bs : List Bool) (b : Bool) (t : ℕ) (ht : t < (tile k b).length)
    (h : fibPrefix n = expand k bs ++ (tile k b).take t) : n < (bs.length+1)*cap := by
  have hl := congrArg List.length h
  rw [length_prefix, List.length_append, List.length_take_of_le ht.le] at hl
  have hb := expand_length k cap hm bs
  have := hm b
  rw [Nat.add_mul, one_mul]
  omega

end CycleExceptions
