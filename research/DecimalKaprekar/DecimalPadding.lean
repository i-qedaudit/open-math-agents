import KaprekarDigits

/-! Interior digit multiplicities in an even base and the fixed-width decimal orbits that lose a leading digit. -/
namespace DecimalPadding
open KaprekarDigits

def hit (j x : ℤ) : ℤ := if j=x then 1 else 0

private theorem hit_nonneg (j x : ℤ) : 0 ≤ hit j x := by
  unfold hit
  split <;> omega

private theorem pair_one (B j x : ℤ) :
    hit j x + hit j (2*B-1-x) ≤ 1 := by
  simp only [hit]
  split <;> split <;> omega

private theorem raw_bound (B j : ℤ) (l : List ℤ) :
    (l.map (hit j)).sum + (l.map (fun x => hit j (2*B-1-x))).sum ≤ (l.length : ℤ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := pair_one B j a
    omega

/-- Outside the highest digit, an output digit occurs at most once more than the number of positive pairs. -/
theorem digit_multiplicity (B j a b : ℤ) (z : ℕ) (t u : List ℤ)
    (rev : (a::t).reverse=b::u) (ab : b ≤ a) (inner : j < 2*B-1) :
    ((output (2*B) a b t u z).map (hit j)).sum ≤ (t.length : ℤ)+2 := by
  rw [output_stat (2*B) a b t u z rev (hit j)]
  have top : hit j (2*B-1)=0 := if_neg (by omega)
  rw [top,mul_zero,add_zero]
  have raw := raw_bound B j (a::t)
  have tail := raw_bound B j t
  have e₁ := hit_nonneg j b
  have e₂ := hit_nonneg j (2*B-1-a)
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at raw
  by_cases L : j=b-1 <;> by_cases H : j=2*B-a
  · have A : hit j a=0 := if_neg (by omega)
    have C : hit j (2*B-1-a)=0 := if_neg (by omega)
    simp only [List.map_cons,List.sum_cons,A,C,zero_add]
    have HL : hit j (b-1)=1 := if_pos L
    have HH : hit j (2*B-a)=1 := if_pos H
    omega
  · have HL : hit j (b-1)=1 := if_pos L
    have HH : hit j (2*B-a)=0 := if_neg H
    omega
  · have HL : hit j (b-1)=0 := if_neg L
    have HH : hit j (2*B-a)=1 := if_pos H
    omega
  · have HL : hit j (b-1)=0 := if_neg L
    have HH : hit j (2*B-a)=0 := if_neg H
    omega

theorem near_constant_width (B j a b : ℤ) (z n : ℕ) (t u : List ℤ)
    (rev : (a::t).reverse=b::u) (ab : b ≤ a) (inner : j < 2*B-1)
    (width : n = 2*(t.length+1)+z)
    (majority : (n : ℤ) ≤ ((output (2*B) a b t u z).map (hit j)).sum+1) :
    n ≤ 4 := by
  have bound := digit_multiplicity B j a b z t u rev ab inner
  omega

theorem top_majority_impossible (n : ℕ) : ¬ (9 : ℤ) ∣ 9*(n : ℤ)+8 := by omega

/-- Take exactly w decimal places, including any zeros on the left. -/
def digits : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,x => x % 10 :: digits n (x/10)

def padded (w x : ℕ) : ℕ :=
  let d := (digits w x).insertionSort (· ≤ ·)
  Nat.ofDigits 10 d - Nat.ofDigits 10 d.reverse

theorem width_two : padded 2 9=81 ∧ padded 2 81=63 ∧ padded 2 63=27 ∧
    padded 2 27=45 ∧ padded 2 45=9 := by decide +kernel

theorem width_three : padded 3 99=891 ∧ padded 3 891=792 ∧ padded 3 792=693 ∧
    padded 3 693=594 ∧ padded 3 594=495 ∧ padded 3 495=495 := by decide +kernel

theorem width_four : padded 4 999=8991 ∧ padded 4 8991=8082 ∧ padded 4 8082=8532 ∧
    padded 4 8532=6174 ∧ padded 4 6174=6174 := by decide +kernel

end DecimalPadding
