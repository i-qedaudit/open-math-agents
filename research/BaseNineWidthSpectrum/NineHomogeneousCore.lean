import NineOddWidths

/-! Homogeneity of the base-nine core transition and its cumulative counts. -/
namespace NineHomogeneousCore
open NineWidthCore NineArithmeticStep NineCensusCuts

def dilate (q : ℕ) (r : Row) : Row := ⟨q*r.a,q*r.b,q*r.c,q*r.mid,q*r.top⟩
def divide (q : ℕ) (r : Row) : Row := ⟨r.a/q,r.b/q,r.c/q,r.mid/q,r.top/q⟩

theorem total (q : ℕ) (r : Row) : mass (dilate q r)=q*mass r := by
  simp only [mass,dilate]
  ring

private def scaleThreshold (q : ℕ) (h : Thresholds) : Thresholds :=
  ⟨q*h.one,q*h.two,q*h.three,q*h.four,q*h.five,q*h.six,q*h.seven⟩

private theorem scale_min (q a b : ℕ) : min (q*a) (q*b)=q*min a b :=
  (mul_min_of_nonneg a b (Nat.zero_le q)).symm

private theorem scale_max (q a b : ℕ) : max (q*a) (q*b)=q*max a b :=
  (mul_max_of_nonneg a b (Nat.zero_le q)).symm

private theorem scaled (q : ℕ) (r : Row) : thresholds (dilate q r)=scaleThreshold q (thresholds r) := by
  simp only [thresholds,scaleThreshold,total]
  simp only [dilate,←Nat.mul_add,←Nat.mul_sub,scale_min,Nat.max_zero,scale_max]

theorem project_dilate (q : ℕ) (r : Row) :
    project (mass (dilate q r)) (thresholds (dilate q r))=dilate q (project (mass r) (thresholds r)) := by
  rw [total,scaled]
  simp only [project,scaleThreshold,dilate,←Nat.mul_sub,←Nat.mul_add]
  congr 1
  rw [show 2*(q*(thresholds r).one)=q*(2*(thresholds r).one) by ring,Nat.mul_sub]

theorem pos_dilate {q : ℕ} (hq : 0<q) (r : Row) : positive (dilate q r) ↔ positive r := by
  simp only [positive,dilate,Nat.mul_pos_iff_of_pos_left hq]

theorem edge_dilate {q : ℕ} (hq : 0<q) (r : Row) :
    edge (dilate q r)=(edge r).map (dilate q) := by
  simp only [edge,project_dilate,pos_dilate hq]
  simp only [scaled,scaleThreshold,Nat.mul_lt_mul_left hq]
  split <;> rfl

theorem prefix_dilate (q : ℕ) (r : Row) (i : ℕ) : cumulative (dilate q r) i=q*cumulative r i := by
  by_cases lim : i<8
  · interval_cases i <;> simp [cumulative,dilate,Nat.mul_add]
  · obtain ⟨k,e⟩ : ∃ k : ℕ, i=8+k := ⟨i-8,by omega⟩
    subst i
    rw [Nat.add_comm 8 k]
    exact total q r

theorem tied_dilate {q : ℕ} (hq : 0<q) (r : Row) : tied (dilate q r)=true ↔ tied r=true := by
  simp only [tie_iff,prefix_dilate,total,←Nat.mul_add,Nat.mul_right_inj hq.ne']

end NineHomogeneousCore
