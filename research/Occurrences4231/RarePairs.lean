import Mathlib

/-! A finite dependence estimate for the probability of no retained pairs.
Weights in [0,1] also give the joint Laplace transform by independent thinning.
An expectation below is any positive linear average of functions. -/

namespace RarePairs
open Finset
variable {Ω : Type*}
abbrev Obs (Ω : Type*) := Ω → ℝ

def miss (fs : List (Obs Ω)) (x : Ω) := (fs.map (fun f => 1-f x)).prod
def total (fs : List (Obs Ω)) (x : Ω) := (fs.map (fun f => f x)).sum
def weights (fs : List (Obs Ω)) : Prop := ∀ f ∈ fs, ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem miss_bounds {fs : List (Obs Ω)} (h : weights fs) (x : Ω) :
    0 ≤ miss fs x ∧ miss fs x ≤ 1 ∧ 1-miss fs x ≤ total fs x := by
  induction fs with
  | nil => simp [miss,total]
  | cons f fs ih =>
    have hf := h f (by simp) x
    have ht : weights fs := fun g hg => h g (by simp [hg])
    obtain ⟨h₀,h₁,h₂⟩ := ih ht
    change 0 ≤ (1-f x)*miss fs x ∧ (1-f x)*miss fs x ≤ 1 ∧
      1-(1-f x)*miss fs x ≤ f x+total fs x
    exact ⟨mul_nonneg (by linarith) h₀,by nlinarith,by nlinarith [mul_nonneg hf.1 (sub_nonneg.mpr h₁)]⟩

theorem missing_neighbors {near far : List (Obs Ω)} (hn : weights near) (hf : weights far)
    (x : Ω) : 0 ≤ miss far x-miss (near++far) x ∧
      miss far x-miss (near++far) x ≤ total near x := by
  have a := miss_bounds hn x
  have b := miss_bounds hf x
  have prod : miss (near++far) x=miss near x*miss far x := by simp [miss,List.prod_append]
  rw [prod]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr a.2.1) b.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr a.2.1) (sub_nonneg.mpr b.2.1)]

variable (E : Obs Ω →ₗ[ℝ] ℝ)
def positive : Prop := ∀ g, (∀ x,0 ≤ g x) → 0 ≤ E g

theorem mono (hp : positive E) {f g : Obs Ω} (h : ∀ x,f x ≤ g x) : E f ≤ E g := by
  have hh := hp (g-f) (fun x => sub_nonneg.mpr (h x))
  rw [map_sub] at hh; linarith

theorem total_mean (fs : List (Obs Ω)) (p : ℝ) (h : ∀ f ∈ fs,E f=p) :
    E (total fs) = fs.length*p := by
  induction fs with
  | nil => change E 0 = _; simp
  | cons f fs ih =>
    change E (f+total fs) = _
    rw [map_add,h f (by simp),ih (fun g hg => h g (by simp [hg]))]
    simp; ring

theorem product_total (f : Obs Ω) (fs : List (Obs Ω)) (b : ℝ)
    (h : ∀ g ∈ fs,E (f*g) ≤ b) : E (f*total fs) ≤ fs.length*b := by
  induction fs with
  | nil => change E (f*0) ≤ _; simp
  | cons g gs ih =>
    change E (f*(g+total gs)) ≤ _
    rw [mul_add,map_add]
    have h₁ := h g (by simp)
    have h₂ := ih (fun v hv => h v (by simp [hv]))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; linarith

theorem one_pair_error (hp : positive E) (f g t S : Obs Ω) (p : ℝ)
    (p₀ : 0 ≤ p) (f₀ : ∀ x,0 ≤ f x)
    (loss : ∀ x,0 ≤ t x-g x ∧ t x-g x ≤ S x)
    (independent : E (f*t)=p*E t) :
    |E ((1-f)*g)-(1-p)*E g| ≤ p*E S+E (f*S) := by
  have d₀ := hp (t-g) (fun x => (loss x).1)
  have d₁ := mono E hp (f:=t-g) (g:=S) (fun x => (loss x).2)
  have k₀ := hp (f*(t-g)) (fun x => mul_nonneg (f₀ x) (loss x).1)
  have k₁ := mono E hp (f:=f*(t-g)) (g:=f*S) (fun x => mul_le_mul_of_nonneg_left (loss x).2 (f₀ x))
  have h : E ((1-f)*g)-(1-p)*E g = E (f*(t-g))-p*E (t-g) := by
    rw [sub_mul,one_mul,mul_sub,map_sub,map_sub,map_sub,independent]
    ring
  rw [h,abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left d₁ p₀, mul_nonneg p₀ d₀]

theorem pair_error (hp : positive E) (f : Obs Ω) (near far : List (Obs Ω)) (p ρ : ℝ)
    (p₀ : 0 ≤ p) (f₀ : ∀ x,0 ≤ f x) (hn : weights near) (hf : weights far)
    (means : ∀ g ∈ near,E g=p) (joint : ∀ g ∈ near,E (f*g) ≤ p*ρ)
    (independent : E (f*miss far)=p*E (miss far)) :
    |E (miss (f::(near++far)))-(1-p)*E (miss (near++far))| ≤ near.length*(p^2+p*ρ) := by
  have h := one_pair_error E hp f (miss (near++far)) (miss far) (total near) p p₀ f₀
    (missing_neighbors hn hf) independent
  have h₂ := product_total E f near (p*ρ) joint
  rw [total_mean E near p means] at h
  change |E ((1-f)*miss (near++far))-(1-p)*E (miss (near++far))| ≤ _
  linarith only [h,h₂]

theorem accumulated_error (Q err : ℕ → ℝ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (h₀ : Q 0=1)
    (n : ℕ) (h : ∀ j < n, |Q (j+1)-(1-p)*Q j| ≤ err j) :
    |Q n-(1-p)^n| ≤ ∑ j ∈ range n,err j := by
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have ha := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hb := h n (Nat.lt_succ_self _)
    rw [sum_range_succ,pow_succ']
    calc
      _ = |(Q (n+1)-(1-p)*Q n)+(1-p)*(Q n-(1-p)^n)| := by congr 1; ring
      _ ≤ |Q (n+1)-(1-p)*Q n|+|(1-p)*(Q n-(1-p)^n)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hp.2)]
        nlinarith [mul_nonneg hp.1 (abs_nonneg (Q n-(1-p)^n))]

end RarePairs
