import FiveIndex
import KaprekarTwo

/-! Doubling the arcs of a three-point configuration gives the base-five successor. -/
namespace FiveArcs
open FiveIndex

def arcs (x : Index) : List ℕ := [x.a,x.a+x.b,x.c]

def doubleArc (m old new : ℕ) :=
  new=2*old ∨ new+m=2*old ∨ new+2*old=m

theorem doubled {x : Index} (h : good x) {d : ℕ} (hd : d∈arcs (successor x)) :
    ∃ e∈arcs x, doubleArc (mass x) e d := by
  rcases x with ⟨a,b,c⟩
  simp only [good] at h
  unfold successor at hd
  dsimp only at hd
  split_ifs at hd <;>
    simp only [arcs,List.mem_cons,List.not_mem_nil,or_false] at hd <;>
    simp only [arcs,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false,doubleArc,mass] <;>
    omega

private theorem signed_double {m d e : ℕ} (h : doubleArc m e d) :
    KaprekarTwo.signed m d (2*(e:ℤ)) := by
  rcases h with h|h|h
  · exact Or.inl (by rw [h]; norm_num)
  · left
    have eq : (d:ℤ)=2*e-m := by omega
    rw [eq]
    simp
  · right
    have eq : (d:ℤ)=(m:ℤ)+ -(2*e) := by omega
    rw [eq]
    simp

private theorem signed_trans {m a b c : ℤ} (h : KaprekarTwo.signed m a b)
    (g : KaprekarTwo.signed m b c) : KaprekarTwo.signed m a c := by
  rcases h with h|h <;> rcases g with g|g
  · exact Or.inl (h.trans g)
  · exact Or.inr (h.trans g)
  · exact Or.inr (h.trans g.neg)
  · exact Or.inl (by simpa using h.trans g.neg)

private theorem signed_scale {m a b : ℤ} (k : ℤ) (h : KaprekarTwo.signed m a b) :
    KaprekarTwo.signed m (k*a) (k*b) := by
  rcases h with h|h
  · exact Or.inl (h.mul_left k)
  · exact Or.inr (by simpa using h.mul_left k)

theorem iter_arcs {x : Index} (h : good x) (k : ℕ) {d : ℕ} (hd : d∈arcs (successor^[k] x)) :
    ∃ e∈arcs x, KaprekarTwo.signed (mass x) d (2^k*e) := by
  induction k generalizing d with
  | zero => exact ⟨d,hd,Or.inl (by simp)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hd
    have stable := iter_good h k
    obtain ⟨e,he,eq⟩ := doubled stable.1 hd
    rw [stable.2] at eq
    obtain ⟨q,hq,prev⟩ := ih he
    refine ⟨q,hq,?_⟩
    simpa only [pow_succ',mul_assoc] using signed_trans (signed_double eq) (signed_scale 2 prev)

private theorem signed_small {m d e : ℕ} (dd : d < m) (ee : 0<e ∧ e < m)
    (sg : KaprekarTwo.signed m d e) : d=e ∨ d+e=m := by
  have d' : (d:ℤ)%(m:ℤ)=d := Int.emod_eq_of_lt (by omega) (by omega)
  rcases sg with same|opposite
  · have e' : (e:ℤ)%(m:ℤ)=e := Int.emod_eq_of_lt (by omega) (by omega)
    change (d:ℤ)%(m:ℤ)=(e:ℤ)%(m:ℤ) at same
    rw [d',e'] at same
    omega
  · have other : (d:ℤ) ≡ (m:ℤ)+ -(e:ℤ) [ZMOD m] := by simpa using opposite
    change (d:ℤ)%(m:ℤ)=((m:ℤ)+ -(e:ℤ))%(m:ℤ) at other
    rw [d',Int.emod_eq_of_lt (by omega) (by omega)] at other
    omega

private theorem arc_bounds {x : Index} (h : good x) {e : ℕ} (he : e∈arcs x) :
    0<e ∧ e < mass x := by
  simp only [arcs,List.mem_cons,List.not_mem_nil,or_false] at he
  unfold good at h
  unfold mass
  omega

/-- A positive arc triple of odd total is determined by its unsigned residues.
The parity rule picks out the unique ordering used for an admissible index. -/
private theorem determine {x y : Index} (hx : good x) (hy : good y) (m : mass y=mass x)
    (matchArcs : ∀ d∈arcs y, ∃ e∈arcs x, d=e ∨ d+e=mass x) : y=x := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨u,v,w⟩
  simp only [good] at hx hy
  simp only [mass] at m matchArcs
  have h₁ := matchArcs u (by simp [arcs])
  have h₂ := matchArcs (u+v) (by simp [arcs])
  have h₃ := matchArcs w (by simp [arcs])
  simp only [arcs,List.exists_mem_cons_iff,List.not_mem_nil,false_and,exists_false,or_false] at h₁ h₂ h₃
  simp only [Index.mk.injEq]
  omega

/-- The least index period divides every exponent returning 2 to either sign of 1. -/
theorem period_dvd {x : Index} (h : good x) {k : ℕ} (hk : KaprekarTwo.signed (mass x) (2^k) 1) :
    Function.minimalPeriod successor x ∣ k := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  apply determine h (iter_good h k).1 (iter_good h k).2
  intro d hd
  obtain ⟨e,he,eq⟩ := iter_arcs h k hd
  have scaled : KaprekarTwo.signed (mass x) (2^k*(e:ℤ)) e := by
    simpa [mul_comm] using signed_scale (e:ℤ) hk
  have db := (arc_bounds (iter_good h k).1 hd).2
  rw [(iter_good h k).2] at db
  exact ⟨e,he,signed_small db (arc_bounds h he) (signed_trans eq scaled)⟩

end FiveArcs
