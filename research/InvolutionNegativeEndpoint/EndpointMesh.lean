import Mathlib

/-! Algebra of uniform second-order expansions at a cell midpoint. -/
namespace EndpointMesh
open Real
noncomputable section

structure Cell where
  h : ℝ
  t : ℝ
  pos : 0 < h
  cap : h ≤ 1
  left : h/2 ≤ t

def Bounded (f : Cell → ℝ) := ∃ A : ℝ, 0 ≤ A ∧ ∀ c, |f c| ≤ A

def weight (c : Cell) := exp (-c.t)

theorem bounded_const (a : ℝ) : Bounded (fun _ => a) := ⟨|a|,abs_nonneg a,fun _ => le_rfl⟩

theorem bounded_add {f g : Cell → ℝ} (hf : Bounded f) (hg : Bounded g) : Bounded (fun c => f c+g c) := by
  obtain ⟨A,a,h⟩ := hf
  obtain ⟨B,b,k⟩ := hg
  exact ⟨A+B,add_nonneg a b,fun c => (abs_add_le _ _).trans (add_le_add (h c) (k c))⟩

theorem bounded_mul {f g : Cell → ℝ} (hf : Bounded f) (hg : Bounded g) : Bounded (fun c => f c*g c) := by
  obtain ⟨A,a,h⟩ := hf
  obtain ⟨B,b,k⟩ := hg
  exact ⟨A*B,mul_nonneg a b,fun c => (abs_mul _ _).le.trans (mul_le_mul (h c) (k c) (abs_nonneg _) a)⟩

theorem bounded_mesh (n : ℕ) : Bounded (fun c : Cell => c.h^n) :=
  ⟨1,zero_le_one,fun c => (abs_of_nonneg (pow_nonneg c.pos.le n)).le.trans (pow_le_one₀ c.pos.le c.cap)⟩

theorem bounded_weight : Bounded weight := by
  refine ⟨1,zero_le_one,fun c => ?_⟩
  rw [weight,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (by linarith [c.pos,c.left])

structure Model (f a b : Cell → ℝ) : Prop where
  leading : Bounded a
  correction : Bounded b
  remainder : ∃ r : Cell → ℝ, Bounded r ∧ ∀ c, f c=a c+c.h^2*b c+c.h^4*r c

theorem exact_model {f : Cell → ℝ} (hf : Bounded f) : Model f f (fun _ => 0) := by
  exact ⟨hf,bounded_const 0,fun _ => 0,bounded_const 0,fun _ => by ring⟩

theorem mesh_model : Model (fun c => c.h^2) (fun _ => 0) (fun _ => 1) := by
  exact ⟨bounded_const 0,bounded_const 1,fun _ => 0,bounded_const 0,fun _ => by ring⟩

theorem from_error {f a b : Cell → ℝ} (ha : Bounded a) (hb : Bounded b) {A : ℝ} (pa : 0 ≤ A)
    (err : ∀ c, |f c-a c-c.h^2*b c| ≤ A*c.h^4) : Model f a b := by
  let r (c : Cell) := (f c-a c-c.h^2*b c)/c.h^4
  refine ⟨ha,hb,r,⟨A,pa,fun c => ?_⟩,fun c => ?_⟩
  · dsimp only [r]
    rw [abs_div,abs_of_pos (pow_pos c.pos 4),div_le_iff₀ (pow_pos c.pos 4)]
    exact err c
  · dsimp [r]
    field_simp [c.pos.ne']
    ring

theorem Model.add {f g a b p q : Cell → ℝ} (m : Model f a b) (n : Model g p q) :
    Model (fun c => f c+g c) (fun c => a c+p c) (fun c => b c+q c) := by
  obtain ⟨u,hu,eu⟩ := m.remainder
  obtain ⟨v,hv,ev⟩ := n.remainder
  exact ⟨bounded_add m.leading n.leading,bounded_add m.correction n.correction,fun c => u c+v c,
    bounded_add hu hv,fun c => by rw [eu,ev]; ring⟩

theorem Model.multiply {f g a b p q : Cell → ℝ} (m : Model f a b) (n : Model g p q) :
    Model (fun c => f c*g c) (fun c => a c*p c) (fun c => a c*q c+b c*p c) := by
  obtain ⟨u,hu,eu⟩ := m.remainder
  obtain ⟨v,hv,ev⟩ := n.remainder
  have bg : Bounded g := by
    simpa only [← funext ev] using bounded_add (bounded_add n.leading (bounded_mul (bounded_mesh 2) n.correction))
      (bounded_mul (bounded_mesh 4) hv)
  refine ⟨bounded_mul m.leading n.leading,bounded_add (bounded_mul m.leading n.correction) (bounded_mul m.correction n.leading),
    fun c => u c*g c+a c*v c+b c*q c+c.h^2*(b c*v c),?_,fun c => ?_⟩
  · exact bounded_add (bounded_add (bounded_add (bounded_mul hu bg) (bounded_mul m.leading hv)) (bounded_mul m.correction n.correction))
      (bounded_mul (bounded_mesh 2) (bounded_mul m.correction hv))
  · dsimp only
    rw [eu c,ev c]
    ring

theorem compare {f g a b p q : Cell → ℝ} (m : Model f a b) (n : Model g p q)
    (ha : ∀ c, a c=p c) (hb : ∀ c, b c=q c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ c, |f c-g c| ≤ A*c.h^4 := by
  obtain ⟨u,⟨U,pu,hu⟩,eu⟩ := m.remainder
  obtain ⟨v,⟨V,pv,hv⟩,ev⟩ := n.remainder
  refine ⟨U+V,add_nonneg pu pv,fun c => ?_⟩
  have e : f c-g c=c.h^4*(u c-v c) := by rw [eu,ev,ha,hb]; ring
  rw [e,abs_mul,abs_of_nonneg (pow_nonneg c.pos.le 4),mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hu c) (hv c))) (pow_nonneg c.pos.le 4)

end
end EndpointMesh
