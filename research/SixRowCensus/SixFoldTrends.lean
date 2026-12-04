import SixFoldLayers

/-! A zero second difference at every state gives an affine law for each coefficient. -/
namespace SixFoldTrends
open SixFoldStats

def slide (b : ℕ) (f : ℕ → ℕ) (j : ℕ) := if j<b then 0 else f (j-b)

theorem slide_comp (a b : ℕ) (f : ℕ → ℕ) : slide a (slide b f)=slide (a+b) f := by
  funext j
  simp only [slide]
  split_ifs <;> first | omega | (congr 1; omega)

theorem pointwise {x y z : Result} (h : Aligned x y z) (j : ℕ) :
    slide 6 (weight x) j+weight z j=2*slide 3 (weight y) j := by
  cases h with
  | empty => simp [slide,weight]
  | paths a line => simpa only [slide,weight,←coefficient_pad] using line j

theorem forecast (p d : ℕ → ℕ) (b k : ℕ) (j : ℕ) :
    slide (b+3*k+6) (fun i => p i+k*d i) j+
      slide (b+3*(k+2)) (fun i => p i+(k+2)*d i) j=
      2*slide (b+3*(k+1)+3) (fun i => p i+(k+1)*d i) j := by
  rw [show b+3*(k+2)=b+3*k+6 by omega,show b+3*(k+1)+3=b+3*k+6 by omega]
  unfold slide
  split_ifs
  · simp
  · ring

theorem explicit (v : ℕ → Result) (p d : ℕ → ℕ) (b : ℕ)
    (recurs : ∀ k, Aligned (v k) (v (k+1)) (v (k+2)))
    (first : weight (v 0)=slide b p)
    (second : weight (v 1)=slide (b+3) (fun i => p i+d i))
    (k : ℕ) : weight (v k)=slide (b+3*k) (fun i => p i+k*d i) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa using first
  | one => simpa using second
  | more k h₀ h₁ =>
    funext j
    have eq := pointwise (recurs k) j
    rw [h₀,h₁,slide_comp,slide_comp,
      show 6+(b+3*k)=b+3*k+6 by omega,show 3+(b+3*(k+1))=b+3*(k+1)+3 by omega] at eq
    exact Nat.add_left_cancel (eq.trans (forecast p d b k j).symm)

theorem explicit_score (v : ℕ → Result) (a : ℕ)
    (recurs : ∀ k, Aligned (v k) (v (k+1)) (v (k+2)))
    (first : height (v 0)=a+1) (k : ℕ) : height (v k)=a+10*k+1 := by
  induction k with
  | zero => simpa using first
  | succ k ih =>
    have step {x y z : Result} (h : Aligned x y z) (live : 0<height x) : height y=height x+10 := by
      cases h with
      | empty => simp [height] at live
      | paths => simp only [height]
    have next := step (recurs k) (by omega)
    omega

end SixFoldTrends
