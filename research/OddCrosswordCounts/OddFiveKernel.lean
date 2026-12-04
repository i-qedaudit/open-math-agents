import Mathlib

/-! Exhaustive count on the thirteen free bits of a half-turn symmetric 5 by 5 grid. -/
namespace OddFiveKernel

/-- The five bits in a row are ordered from left to right, low bit first. -/
def reverseRow (r : ℕ) : ℕ :=
  (r % 2)*16 + ((r/2)%2)*8 + ((r/4)%2)*4 + ((r/8)%2)*2 + ((r/16)%2)

/-- Extend the left three bits of the middle row by reflection. -/
def middleRow (h : ℕ) : ℕ := h + (h%2)*16 + ((h/2)%2)*8

/-- A nonempty row in which every white cell has a horizontal white neighbor. -/
def horizontal (r : ℕ) : Bool :=
  r != 0 && (r &&& ((r <<< 1) ||| (r >>> 1))) == r

def contacts (a b c : ℕ) : Bool := b &&& (a ||| c) == b

/-- Repeat a five-bit row on all five rows. -/
def repeatRow (r : ℕ) : ℕ := r ||| (r <<< 5) ||| (r <<< 10) ||| (r <<< 15) ||| (r <<< 20)

/-- Horizontal shifts exclude the outward edge in their direction of travel. -/
def grow (board seen : ℕ) : ℕ :=
  seen ||| (board &&& ((seen <<< 5) ||| (seen >>> 5) |||
    ((seen &&& repeatRow 0b01111) <<< 1) ||| ((seen &&& repeatRow 0b11110) >>> 1)))

def flood (board : ℕ) : ℕ → ℕ → Bool
  | 0, seen => seen == board
  | steps+1, seen =>
    let next := grow board seen
    if next == seen then seen == board else flood board steps next

/-- The first two rows and the first three cells of the middle row are free. -/
def accepts (a b h : ℕ) : Bool := Id.run do
  let c := middleRow h
  if !(horizontal a && horizontal b && horizontal c) then return false
  let d := reverseRow b
  let e := reverseRow a
  if (a ||| b ||| c ||| d ||| e) != 31 then return false
  if !(contacts 0 a b && contacts a b c && contacts b c d) then return false
  let board := a + (b <<< 5) + (c <<< 10) + (d <<< 15) + (e <<< 20)
  -- Full dimension gives a white cell in the top row.
  let seed := if a%2 == 1 then 1 else if a%4 == 2 then 2 else
              if a%8 == 4 then 4 else if a%16 == 8 then 8 else 16
  return flood board 24 seed

def counts (a : ℕ) : ℕ :=
  ((List.range 32).map fun b => ((List.range 8).filter fun h => accepts a b h).length).sum

/-- The exhaustive count, grouping the 8192 symmetric colorings by their top row. -/
def puzzleCount : ℕ := ((List.range 32).map counts).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem five_by_five : puzzleCount = 59 := by decide +kernel

def fourCornersBlack (centerWhite : Bool) : ℕ :=
  (((List.range 32).filter fun a => (a &&& 17) == 0).map fun a =>
    ((List.range 32).map fun b => ((List.range 8).filter fun h =>
      decide (4 ≤ h) == centerWhite && accepts a b h).length).sum).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem corner_counts : fourCornersBlack true = 11 ∧ fourCornersBlack false = 9 := by decide +kernel

theorem two_missing : accepts 12 28 7 = true ∧ accepts 12 28 3 = false ∧
    accepts 6 7 7 = true ∧ accepts 6 7 3 = false := by decide +kernel

end OddFiveKernel
