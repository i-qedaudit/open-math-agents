import Mathlib

/-!
# Equivalent formulations and structural reductions of Tutte's four-flow conjecture

The marked theorems below apply to finite labelled multigraphs in an arbitrary
reference orientation. The endpoint definitions are those of @pyaf's statement
in lefttosolve2/open-math-agents. No proof of Tutte's open conjecture is assumed.

* An even edge set has a balanced signing, including on loops and parallel edges.
* A nowhere-zero integer four-flow exists exactly when two even edge sets cover
  the graph, or equivalently when an even edge set meets every odd cut.
* Two edge-disjoint connected spanning subgraphs suffice for a four-flow.
* Across a cut of size at most three, existence is equivalent to existence on
  each smaller contraction; six linear recolorings align the boundary labels.
* For every excluded minor, it suffices to consider graphs without a bond of
  size at most three with two or more vertices on each side. The cubic case is
  equivalent to proper three-edge-colorability. The final conditional theorem
  also removes graphs of even degree and those with two spanning trees.

Original question: https://www.openproblemgarden.org/op/4_flow_conjecture
Conventions: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/opg-4-flow-conjecture.lean
Classical flow theory: https://doi.org/10.1016/0095-8956(79)90057-1
Formalization: @i-qedaudit.
-/

namespace OMA.S_opg_4_flow_conjecture

/-- `u` and `w` are joined by an edge other than `e` (in either direction). -/
def AdjWithout {V E : Type} (tail head : E → V) (e : E) (u w : V) : Prop :=
  ∃ e' : E, e' ≠ e ∧ ((tail e' = u ∧ head e' = w) ∨ (tail e' = w ∧ head e' = u))

/-- The multigraph has no bridge: the endpoints of every edge stay connected without it. -/
def Bridgeless {V E : Type} (tail head : E → V) : Prop :=
  ∀ e : E, Relation.ReflTransGen (AdjWithout tail head e) (tail e) (head e)

/-- `f` is a nowhere-zero `k`-flow for the oriented multigraph `(tail, head)`. -/
def IsNowhereZeroFlow {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (k : ℕ) (f : E → ℤ) : Prop :=
  (∀ e, 0 < |f e| ∧ |f e| < k) ∧
  ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
    ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e

/-- The Petersen graph, as the Kneser graph `K(5,2)`. -/
def petersen : SimpleGraph {s : Finset (Fin 5) // s.card = 2} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

/-- Some edge of the multigraph has one endpoint in `A` and the other in `B`. -/
def EdgeBetween {V E : Type} (tail head : E → V) (A B : Set V) : Prop :=
  ∃ e : E, (tail e ∈ A ∧ head e ∈ B) ∨ (tail e ∈ B ∧ head e ∈ A)

/-- `B` induces a connected subgraph: any two of its vertices are joined by a walk inside `B`. -/
def InducesConnected {V E : Type} (tail head : E → V) (B : Set V) : Prop :=
  ∀ u ∈ B, ∀ w ∈ B,
    Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ EdgeBetween tail head {x} {y}) u w

/-- The multigraph has a minor isomorphic to the simple graph `H`, given by branch sets. -/
def HasMinor {V E P : Type} (tail head : E → V) (H : SimpleGraph P) : Prop :=
  ∃ B : P → Set V, (∀ p, (B p).Nonempty) ∧ (∀ p q, p ≠ q → Disjoint (B p) (B q)) ∧
    (∀ p, InducesConnected tail head (B p)) ∧
    ∀ p q, H.Adj p q → EdgeBetween tail head (B p) (B q)

end OMA.S_opg_4_flow_conjecture

namespace FourFlow
open Finset
variable {V E : Type} [DecidableEq V]

/-- One edge's contribution to net inflow. -/
def inc (u w x : V) : ℤ := (if w = x then 1 else 0) - (if u = x then 1 else 0)

private theorem splice (u v a b : V) (h : inc a b v ≠ 0) :
    ∃ w : V, ∃ z : ℤ, (z = 1 ∨ z = -1) ∧
      ∀ x, inc u w x = inc u v x + z * inc a b x := by
  by_cases ha : a = v
  · subst a
    exact ⟨b, 1, Or.inl rfl, fun x => by simp only [inc, one_mul]; ring⟩
  · have hb : b = v := by by_contra hb; simp [inc, ha, hb] at h
    subst b
    exact ⟨a, -1, Or.inr rfl, fun x => by simp only [inc]; ring⟩

/-- Pair two edges at one of their common endpoints and splice them into a
single edge. Orient the smaller graph recursively and undo the splice. -/
theorem sign_even (s : Finset E) (F : E → V → ℤ)
    (hedge : ∀ e ∈ s, ∃ u w : V, F e = inc u w)
    (heven : ∀ x, (∑ e ∈ s, F e x) % 2 = 0) :
    ∃ f : E → ℤ, (∀ e ∈ s, f e = 1 ∨ f e = -1) ∧
      ∀ x, ∑ e ∈ s, f e * F e x = 0 := by
  classical
  revert F
  refine Finset.strongInductionOn s ?_
  intro s ih F hedge heven
  by_cases h0 : s = ∅
  · subst s; exact ⟨fun _ => 1, by simp, by simp⟩
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr h0
  obtain ⟨u,v,huv⟩ := hedge e he
  let t := s.erase e
  have hest : e ∉ t := Finset.notMem_erase _ _
  have hst : insert e t = s := Finset.insert_erase he
  have htlt : t ⊂ s := Finset.erase_ssubset he
  have hts : t ⊆ s := Finset.erase_subset _ _
  by_cases huv' : u = v
  · subst v
    have hF0 (x : V) : F e x = 0 := by simp [huv, inc]
    have htpar (x : V) : (∑ k ∈ t, F k x) % 2 = 0 := by
      simpa only [← hst, sum_insert hest, hF0, zero_add] using heven x
    obtain ⟨g,hg,hbal⟩ := ih t htlt F (fun k hk => hedge k (hts hk)) htpar
    let f (k : E) := if k = e then (1 : ℤ) else g k
    have hsame (k : E) (hk : k ∈ t) : f k = g k := by
      have hke : k ≠ e := Finset.ne_of_mem_erase hk
      simp [f, hke]
    refine ⟨f, ?_, ?_⟩
    · rw [← hst]
      intro k hk
      rcases mem_insert.mp hk with rfl | hkt
      · simp [f]
      · simpa only [hsame k hkt] using hg k hkt
    · intro x
      rw [← hst, sum_insert hest, hF0, mul_zero, zero_add, ← hbal x]
      exact sum_congr rfl (fun k hk => by rw [hsame k hk])
  · have hin : F e v = 1 := by simp [huv, inc, huv']
    have hjex : ∃ j ∈ t, F j v ≠ 0 := by
      by_contra! hz
      have hzsum : ∑ j ∈ t, F j v = 0 := sum_eq_zero hz
      have hv := heven v
      rw [← hst, sum_insert hest, hin, hzsum] at hv
      norm_num at hv
    obtain ⟨j,hjt,hjv⟩ := hjex
    obtain ⟨a,b,hab⟩ := hedge j (hts hjt)
    obtain ⟨w,z,hz,hsplice⟩ := splice u v a b (by simpa only [hab] using hjv)
    have hjne : j ≠ e := Finset.ne_of_mem_erase hjt
    let q := t.erase j
    have hjq : j ∉ q := Finset.notMem_erase _ _
    have hqt : insert j q = t := Finset.insert_erase hjt
    have hqt_sub : q ⊆ t := Finset.erase_subset _ _
    let G (k : E) := if k = j then inc u w else F k
    have hGj (x : V) : G j x = F e x + z * F j x := by
      simpa [G, huv, hab] using hsplice x
    have hGq (k : E) (hk : k ∈ q) : G k = F k := by
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      simp [G, hkj]
    have hshape : ∀ k ∈ t, ∃ x y : V, G k = inc x y := by
      intro k hk
      by_cases hkj : k = j
      · subst k; exact ⟨u,w, by simp [G]⟩
      · simpa only [G, if_neg hkj] using hedge k (hts hk)
    have hpar (x : V) : (∑ k ∈ t, G k x) % 2 = 0 := by
      have heq : ∑ k ∈ q, G k x = ∑ k ∈ q, F k x :=
        sum_congr rfl (fun k hk => by rw [hGq k hk])
      have hx := heven x
      rw [← hst, sum_insert hest, ← hqt, sum_insert hjq] at hx
      rw [← hqt, sum_insert hjq, hGj, heq]
      rcases hz with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> omega
    obtain ⟨g,hg,hbal⟩ := ih t htlt G hshape hpar
    let f (k : E) := if k = e then g j else if k = j then z * g j else g k
    have hfq (k : E) (hk : k ∈ q) : f k = g k := by
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hke : k ≠ e := Finset.ne_of_mem_erase (hqt_sub hk)
      simp [f,hke,hkj]
    have hfe : f e = g j := by simp [f]
    have hfj : f j = z * g j := by simp [f,hjne]
    refine ⟨f, ?_, ?_⟩
    · rw [← hst, ← hqt]
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · rw [hfe]; exact hg j hjt
      rcases mem_insert.mp hk with hkj | hk
      · subst k
        rw [hfj]; rcases hg j hjt with h | h <;> rcases hz with rfl | rfl <;> simp [h]
      · rw [hfq k hk]; exact hg k (hqt_sub hk)
    · intro x
      have hrest : ∑ k ∈ q, f k * F k x = ∑ k ∈ q, g k * G k x :=
        sum_congr rfl (fun k hk => by rw [hfq k hk, hGq k hk])
      have hx := hbal x
      rw [← hqt, sum_insert hjq, hGj] at hx
      rw [← hst, sum_insert hest, ← hqt, sum_insert hjq, hrest, hfe, hfj]
      linear_combination hx

end FourFlow

namespace FourFlow
open Finset OMA.S_opg_4_flow_conjecture
variable {V E : Type} [DecidableEq V] [Fintype E]

def Balance (tail head : E → V) (f : E → ℤ) : Prop :=
  ∀ x, ∑ e, f e * inc (tail e) (head e) x = 0

/-- Parity of net incidence is parity of degree. Loops contribute zero modulo two. -/
def EvenEdges (tail head : E → V) (A : Finset E) : Prop :=
  ∀ x, (∑ e ∈ A, inc (tail e) (head e) x) % 2 = 0

def TwoEvenCovers (tail head : E → V) : Prop :=
  ∃ A B : Finset E, EvenEdges tail head A ∧ EvenEdges tail head B ∧
    ∀ e, e ∈ A ∨ e ∈ B

theorem balance_iff (tail head : E → V) (f : E → ℤ) :
    Balance tail head f ↔
      ∀ x, (∑ e ∈ univ.filter (fun e => head e = x), f e) =
        ∑ e ∈ univ.filter (fun e => tail e = x), f e := by
  unfold Balance
  apply forall_congr'
  intro x
  rw [sum_filter, sum_filter]
  conv_rhs => rw [← sub_eq_zero, ← sum_sub_distrib]
  have heq : ∑ e, f e * inc (tail e) (head e) x =
      ∑ e, ((if head e = x then f e else 0) - (if tail e = x then f e else 0)) := by
    apply sum_congr rfl
    intro e _
    by_cases h : head e = x <;> by_cases t : tail e = x <;> simp [inc,h,t]
  rw [heq]

theorem orient_edges (tail head : E → V) (A : Finset E) (hA : EvenEdges tail head A) :
    ∃ g : E → ℤ, Balance tail head g ∧
      (∀ e ∈ A, g e = 1 ∨ g e = -1) ∧ (∀ e ∉ A, g e = 0) := by
  classical
  obtain ⟨a,ha,hs⟩ := sign_even A (fun e => inc (tail e) (head e))
    (fun e _ => ⟨tail e,head e,rfl⟩) hA
  let g (e : E) := if e ∈ A then a e else (0 : ℤ)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x
    calc
      ∑ e, g e * inc (tail e) (head e) x = ∑ e ∈ A, g e * inc (tail e) (head e) x :=
        (sum_subset (subset_univ A) (fun e _ hn => by simp [g,hn])).symm
      _ = ∑ e ∈ A, a e * inc (tail e) (head e) x :=
        sum_congr rfl (fun e he => by simp [g,he])
      _ = 0 := hs x
  · intro e he; simpa [g,he] using ha e he
  · intro e he; simp [g,he]

theorem sum_of_balanced (tail head : E → V) (a b : E → ℤ)
    (ha : Balance tail head a) (hb : Balance tail head b) :
    Balance tail head (fun e => a e + 2 * b e) := by
  intro x
  calc
    ∑ e, (a e + 2 * b e) * inc (tail e) (head e) x =
      ∑ e, (a e * inc (tail e) (head e) x + 2 * (b e * inc (tail e) (head e) x)) :=
      sum_congr rfl (fun _ _ => by ring)
    _ = 0 := by rw [sum_add_distrib, ← mul_sum, ha x, hb x]; norm_num

theorem flow_of_cover (tail head : E → V) (h : TwoEvenCovers tail head) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f := by
  obtain ⟨A,B,hA,hB,hAB⟩ := h
  obtain ⟨g,hg,gA,g0⟩ := orient_edges tail head A hA
  obtain ⟨h,hh,hB,h0⟩ := orient_edges tail head B hB
  refine ⟨fun e => g e + 2 * h e, ?_, (balance_iff ..).mp (sum_of_balanced _ _ _ _ hg hh)⟩
  intro e
  have gv : g e = 1 ∨ g e = -1 ∨ g e = 0 := by
    by_cases hm : e ∈ A
    · rcases gA e hm with hp | hp <;> omega
    · exact Or.inr (Or.inr (g0 e hm))
  have hv : h e = 1 ∨ h e = -1 ∨ h e = 0 := by
    by_cases hm : e ∈ B
    · rcases hB e hm with hp | hp <;> omega
    · exact Or.inr (Or.inr (h0 e hm))
  have hn : g e ≠ 0 ∨ h e ≠ 0 := by
    rcases hAB e with hm | hm
    · left; rcases gA e hm with hp | hp <;> omega
    · right; rcases hB e hm with hp | hp <;> omega
  rcases gv with hg | hg | hg <;> rcases hv with hh | hh | hh <;> simp_all

def oddEdges (f : E → ℤ) : Finset E := univ.filter (fun e => f e % 2 = 1)

theorem odd_even (tail head : E → V) (f : E → ℤ) (hf : Balance tail head f) :
    EvenEdges tail head (oddEdges f) := by
  intro x
  rw [oddEdges, sum_filter]
  have h := Int.ModEq.sum (s := (univ : Finset E))
    (f := fun e => if f e % 2 = 1 then inc (tail e) (head e) x else 0)
    (g := fun e => f e * inc (tail e) (head e) x) (n := 2) (by
      intro e _
      have hmod : (if f e % 2 = 1 then (1 : ℤ) else 0) ≡ f e [ZMOD 2] := by
        unfold Int.ModEq; split <;> omega
      simpa [ite_mul] using hmod.mul_right (inc (tail e) (head e) x))
  rw [hf x] at h
  exact h

theorem cover_of_flow (tail head : E → V) (f : E → ℤ)
    (hf : IsNowhereZeroFlow tail head 4 f) : TwoEvenCovers tail head := by
  classical
  have hbal : Balance tail head f := (balance_iff ..).mpr hf.2
  let A := oddEdges f
  have hA : EvenEdges tail head A := odd_even _ _ _ hbal
  obtain ⟨g,hg,gA,g0⟩ := orient_edges tail head A hA
  let q (e : E) := (f e - g e) / 2
  have splitf (e : E) : f e = g e + 2 * q e := by
    by_cases h : e ∈ A
    · have hodd : f e % 2 = 1 := (mem_filter.mp h).2
      rcases gA e h with h1 | h1 <;> dsimp [q] <;> omega
    · have heven : f e % 2 ≠ 1 := by simpa [A,oddEdges] using h
      have h0 := g0 e h
      dsimp [q]; omega
  have hq : Balance tail head q := by
    intro x
    have hx : (∑ e, f e * inc (tail e) (head e) x) =
        (∑ e, g e * inc (tail e) (head e) x) + 2 * ∑ e, q e * inc (tail e) (head e) x := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      calc
        f e * inc (tail e) (head e) x = (g e + 2 * q e) * inc (tail e) (head e) x := by
          exact congrArg (fun z : ℤ => z * inc (tail e) (head e) x) (splitf e)
        _ = _ := by ring
    rw [hbal x, hg x] at hx
    omega
  refine ⟨A, oddEdges q, hA, odd_even _ _ _ hq, ?_⟩
  intro e
  by_cases he : e ∈ A
  · exact Or.inl he
  · right
    have hg0 := g0 e he
    have hs := splitf e
    obtain ⟨hpos,hsmall⟩ := hf.1 e
    change |f e| < (4 : ℤ) at hsmall
    rw [abs_lt] at hsmall
    have hne : f e ≠ 0 := abs_pos.mp hpos
    simp only [oddEdges, mem_filter, mem_univ, true_and]
    omega

/-- The two-even-subgraphs characterization for arbitrary finite multigraphs
in the exact integer-flow conventions of the Open Problem Garden statement. -/
theorem flow_iff_two_even (tail head : E → V) :
    (∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f) ↔ TwoEvenCovers tail head :=
  ⟨fun ⟨f,hf⟩ => cover_of_flow tail head f hf, flow_of_cover tail head⟩

end FourFlow

namespace FourFlow
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E]

/-- The boundary column of an edge over the field with two elements. -/
def column (u v : V) : V → ZMod 2 := Pi.single v 1 - Pi.single u 1

theorem column_apply (u v x : V) : column u v x = (inc u v x : ZMod 2) := by
  by_cases hu : u = x <;> by_cases hv : v = x <;>
    simp [column,inc,hu,hv,eq_comm]

omit [Fintype E] in
theorem even_iff_boundary (tail head : E → V) (A : Finset E) :
    EvenEdges tail head A ↔ ∑ e ∈ A, column (tail e) (head e) = 0 := by
  have hpoint (x : V) :
      (∑ e ∈ A, column (tail e) (head e)) x =
        ((∑ e ∈ A, inc (tail e) (head e) x : ℤ) : ZMod 2) := by
    simp [Finset.sum_apply, column_apply]
  constructor
  · intro h
    funext x
    rw [hpoint, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero (h x)
  · intro h x
    have h0 := congrFun h x
    rw [hpoint, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact Int.emod_eq_zero_of_dvd h0

/-- A potential taking values in bits marks a cut. Potentials constant across
A are exactly the unions of components of the subgraph with edge set A. -/
def QuotientEven (tail head : E → V) (A : Finset E) : Prop :=
  ∀ p : V → ZMod 2, (∀ e ∈ A, p (head e) = p (tail e)) →
    ∑ e, (p (head e) - p (tail e)) = 0

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x

/-- The parity correction on A is a span-membership problem for the
incidence columns. Its solutions specify which edges to omit. -/
theorem extend_even (tail head : E → V) (A : Finset E) (h : QuotientEven tail head A) :
    ∃ B : Finset E, EvenEdges tail head B ∧ ∀ e, e ∈ A ∨ e ∈ B := by
  classical
  let d (e : E) := column (tail e) (head e)
  let a (e : E) : V → ZMod 2 := if e ∈ A then d e else 0
  let W := Submodule.span (ZMod 2) (Set.range a)
  have ht : (∑ e, d e) ∈ W := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := W),
      Submodule.mem_dualCoannihilator]
    intro φ hφ
    have hv := (Submodule.mem_dualAnnihilator (W := W) φ).mp hφ
    let p (v : V) := φ (Pi.single v 1)
    have hed (e : E) : φ (d e) = p (head e) - p (tail e) := by simp [d,column,p]
    have hconst (e : E) (he : e ∈ A) : p (head e) = p (tail e) := by
      have hmem : a e ∈ W := Submodule.subset_span (Set.mem_range_self e)
      have hz := hv (a e) hmem
      rw [show a e = d e by simp [a,he], hed] at hz
      exact sub_eq_zero.mp hz
    rw [map_sum]
    simpa only [hed] using h p hconst
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ZMod 2)).mp ht
  let B := univ.filter (fun e => e ∉ A ∨ c e = 0)
  refine ⟨B, (even_iff_boundary _ _ _).mpr ?_, ?_⟩
  · change ∑ e ∈ B, d e = 0
    have hs : (∑ e ∈ B, d e) + (∑ e, c e • a e) = ∑ e, d e := by
      rw [show B = univ.filter (fun e => e ∉ A ∨ c e = 0) by rfl, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro e _
      by_cases he : e ∈ A
      · rcases bit_cases (c e) with hc | hc <;> simp [a,he,hc]
      · simp [a,he]
    rw [hc] at hs
    exact add_right_cancel (show (∑ e ∈ B, d e) + (∑ e, d e) = 0 + ∑ e, d e by simpa using hs)
  · intro e
    by_cases he : e ∈ A
    · exact Or.inl he
    · right; simp [B,he]

private noncomputable def cutForm [Fintype V] (p : V → ZMod 2) :
    (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ x, p x • LinearMap.proj (R := ZMod 2) (φ := fun _ : V => ZMod 2) x

private theorem cutForm_single [Fintype V] (p : V → ZMod 2) (v : V) :
    cutForm p (Pi.single v 1) = p v := by
  classical
  simp [cutForm, LinearMap.sum_apply, LinearMap.smul_apply, Pi.single_apply,
    mul_ite]

theorem quotient_even_of_extension [Fintype V] (tail head : E → V) (A B : Finset E)
    (hB : EvenEdges tail head B) (hAB : ∀ e, e ∈ A ∨ e ∈ B) :
    QuotientEven tail head A := by
  classical
  intro p hp
  have heq (e : E) : cutForm p (column (tail e) (head e)) = p (head e) - p (tail e) := by
    simp [column,cutForm_single]
  have hz := congrArg (cutForm p) ((even_iff_boundary _ _ _).mp hB)
  rw [map_sum, map_zero] at hz
  simp only [heq] at hz
  calc
    ∑ e, (p (head e) - p (tail e)) = ∑ e ∈ B, (p (head e) - p (tail e)) :=
      (sum_subset (subset_univ B) (fun e _ he => sub_eq_zero.mpr (hp e ((hAB e).resolve_right he)))).symm
    _ = 0 := hz

theorem flow_iff_quotient_even [Fintype V] (tail head : E → V) :
    (∃ f : E → ℤ, OMA.S_opg_4_flow_conjecture.IsNowhereZeroFlow tail head 4 f) ↔
      ∃ A : Finset E, EvenEdges tail head A ∧ QuotientEven tail head A := by
  rw [flow_iff_two_even]
  constructor
  · rintro ⟨A,B,hA,hB,hcover⟩
    exact ⟨A,hA,quotient_even_of_extension tail head A B hB hcover⟩
  · rintro ⟨A,hA,h⟩
    obtain ⟨B,hB,hcover⟩ := extend_even tail head A h
    exact ⟨A,B,hA,hB,hcover⟩

end FourFlow

namespace FourFlow
open Finset OMA.S_opg_4_flow_conjecture
variable {V E : Type} [DecidableEq V] [Fintype E]

def cutSize (tail head : E → V) (U : Finset V) : ℕ :=
  (univ.filter (fun e => decide (head e ∈ U) ≠ decide (tail e ∈ U))).card

private def bitOf (U : Finset V) (x : V) : ZMod 2 := if x ∈ U then 1 else 0

private theorem bit_cut_sum (tail head : E → V) (U : Finset V) :
    (∑ e, (bitOf U (head e) - bitOf U (tail e))) = (cutSize tail head U : ZMod 2) := by
  classical
  unfold cutSize
  rw [show ∀ S : Finset E, (S.card : ZMod 2) = ∑ _e ∈ S, (1 : ZMod 2) by simp, sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases hh : head e ∈ U <;> by_cases ht : tail e ∈ U <;> simp [bitOf,hh,ht]

theorem quotient_even_iff_cuts [Fintype V] (tail head : E → V) (A : Finset E) :
    QuotientEven tail head A ↔
      ∀ U : Finset V, (∀ e ∈ A, (head e ∈ U ↔ tail e ∈ U)) → Even (cutSize tail head U) := by
  classical
  constructor
  · intro h U hA
    apply ZMod.natCast_eq_zero_iff_even.mp
    rw [← bit_cut_sum]
    apply h (bitOf U)
    intro e he
    simp only [bitOf, hA e he]
  · intro h p hp
    let U := univ.filter (fun x => p x = 1)
    have hbit (x : V) : bitOf U x = p x := by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (p x) with hx | hx <;> simp [bitOf,U,hx]
    have hU (e : E) (he : e ∈ A) : head e ∈ U ↔ tail e ∈ U := by
      simp [U, hp e he]
    have hx := ZMod.natCast_eq_zero_iff_even.mpr (h U hU)
    rw [← bit_cut_sum] at hx
    simpa only [hbit] using hx

omit [Fintype E] in
theorem even_iff_degree (tail head : E → V) (A : Finset E) :
    EvenEdges tail head A ↔ ∀ v, Even ((A.filter (fun e => head e = v)).card +
      (A.filter (fun e => tail e = v)).card) := by
  classical
  unfold EvenEdges
  apply forall_congr'
  intro v
  have h (j : E → V) : (∑ e ∈ A, if j e = v then (1 : ℤ) else 0) =
      ((A.filter (fun e => j e = v)).card : ℤ) := by rw [← sum_filter]; simp
  simp only [inc, sum_sub_distrib, h, Nat.even_iff]
  omega

/-- An even edge subset hits every odd cut exactly when a four-flow exists.
Cut sizes count parallel edges separately; degrees count loops twice. -/
theorem flow_iff_hits_odd_cuts [Fintype V] (tail head : E → V) :
    (∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f) ↔
      ∃ A : Finset E,
        (∀ v, Even ((A.filter (fun e => head e = v)).card + (A.filter (fun e => tail e = v)).card)) ∧
        ∀ U : Finset V, Odd (cutSize tail head U) →
          ∃ e ∈ A, decide (head e ∈ U) ≠ decide (tail e ∈ U) := by
  classical
  rw [flow_iff_quotient_even]
  apply exists_congr
  intro A
  rw [even_iff_degree, quotient_even_iff_cuts]
  apply and_congr_right
  intro _
  constructor
  · intro h U hodd
    by_contra! hn
    have he (e : E) (hm : e ∈ A) : head e ∈ U ↔ tail e ∈ U := by simpa using hn e hm
    exact (Nat.not_even_iff_odd.mpr hodd) (h U he)
  · intro h U hA
    by_contra! hn
    obtain ⟨e,he,hne⟩ := h U (Nat.not_even_iff_odd.mp hn)
    exact hne (by simp only [hA e he])

/-- Connectivity of the spanning subgraph using the labelled edge set S. -/
def Connects (tail head : E → V) (S : Finset E) : Prop :=
  ∀ u v : V, Relation.ReflTransGen
    (fun x y => ∃ e ∈ S, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u v

omit [DecidableEq V] in
theorem quotient_even_of_connects (tail head : E → V) (S : Finset E)
    (hs : Connects tail head S) : QuotientEven tail head S := by
  intro p hp
  have hconstant (u v : V) : p u = p v := by
    induction hs u v with
    | refl => rfl
    | tail _ hxy ih =>
      obtain ⟨e,he,⟨ht,hh⟩ | ⟨ht,hh⟩⟩ := hxy
      · exact ih.trans (by simpa only [ht,hh] using (hp e he).symm)
      · exact ih.trans (by simpa only [ht,hh] using hp e he)
  exact sum_eq_zero (fun e _ => sub_eq_zero.mpr (hconstant _ _))

/-- Two edge-disjoint connected spanning subgraphs suffice. In particular this
gives an integer nowhere-zero four-flow from two edge-disjoint spanning trees. -/
theorem flow_of_disjoint_connected [Fintype V] (tail head : E → V) (S T : Finset E)
    (hST : Disjoint S T) (hs : Connects tail head S) (ht : Connects tail head T) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f := by
  obtain ⟨A,hA,hcover⟩ := extend_even tail head T (quotient_even_of_connects _ _ _ ht)
  have hsub : S ⊆ A := fun e he => (hcover e).resolve_left (Finset.disjoint_left.mp hST he)
  have hconn : Connects tail head A := by
    intro u v
    apply Relation.ReflTransGen.mono _ u v (hs u v)
    rintro x y ⟨e,he,hexy⟩
    exact ⟨e,hsub he,hexy⟩
  exact (flow_iff_quotient_even _ _).mpr ⟨A,hA,quotient_even_of_connects _ _ _ hconn⟩

end FourFlow

namespace FourFlow
open Finset OMA.S_opg_4_flow_conjecture
variable {V E : Type} [DecidableEq V] [Fintype E]

abbrev Color := ZMod 2 × ZMod 2

def law (tail head : E → V) (c : E → Color) (v : V) : Color :=
  ∑ e, column (tail e) (head e) v • c e

def ColorsOn (tail head : E → V) (U : Set V) : Prop :=
  ∃ c : E → Color, (∀ e, c e ≠ 0) ∧ ∀ v ∈ U, law tail head c v = 0

private theorem bits (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x

private theorem support_iff (tail head : E → V) (g : E → ZMod 2) :
    EvenEdges tail head (univ.filter (fun e => g e = 1)) ↔
      ∀ v, ∑ e, column (tail e) (head e) v * g e = 0 := by
  rw [even_iff_boundary]
  have h (v : V) : (∑ e ∈ univ.filter (fun e => g e = 1), column (tail e) (head e)) v =
      ∑ e, column (tail e) (head e) v * g e := by
    rw [Finset.sum_apply, sum_filter]
    apply sum_congr rfl
    intro e _
    rcases bits (g e) with hz | hz <;> simp [hz]
  exact ⟨fun h0 v => by simp only [← h, h0, Pi.zero_apply], fun hz => funext fun v => (h v).trans (hz v)⟩

private def signBit (A : Finset E) (e : E) [Decidable (e ∈ A)] : ZMod 2 := if e ∈ A then 1 else 0

theorem flow_iff_colors (tail head : E → V) :
    (∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f) ↔ ColorsOn tail head Set.univ := by
  classical
  rw [flow_iff_two_even]
  constructor
  · rintro ⟨A,B,hA,hB,hcover⟩
    let c (e : E) : Color := (signBit A e, signBit B e)
    refine ⟨c, ?_, ?_⟩
    · intro e hz
      rcases hcover e with he | he
      · have hh := congrArg Prod.fst hz; simp [c,signBit,he] at hh
      · have hh := congrArg Prod.snd hz; simp [c,signBit,he] at hh
    · intro v _
      have hset (S : Finset E) : univ.filter (fun e => signBit S e = 1) = S := by
        ext e; by_cases he : e ∈ S <;> simp [signBit,he]
      have ha := (support_iff tail head (fun e => signBit A e)).mp (by rwa [hset])
      have hb := (support_iff tail head (fun e => signBit B e)).mp (by rwa [hset])
      apply Prod.ext
      · simpa [law, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, c] using ha v
      · simpa [law, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, c] using hb v
  · rintro ⟨c,hn,hc⟩
    let A := univ.filter (fun e => (c e).1 = 1)
    let B := univ.filter (fun e => (c e).2 = 1)
    refine ⟨A,B,(support_iff ..).mpr ?_,(support_iff ..).mpr ?_,?_⟩
    · intro v
      simpa [law, Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst (hc v trivial)
    · intro v
      simpa [law, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd (hc v trivial)
    · intro e
      rcases bits (c e).1 with h | h
      · right
        rcases bits (c e).2 with hz | hz
        · exact False.elim (hn e (Prod.ext h hz))
        · simp [B,hz]
      · left; simp [A,h]

/-- The six invertible linear maps of the two-dimensional binary space. -/
def recolor (i : Fin 6) (x : Color) : Color :=
  match i with
  | 0 => x
  | 1 => (x.2,x.1)
  | 2 => (x.1 + x.2,x.2)
  | 3 => (x.1,x.1 + x.2)
  | 4 => (x.2,x.1 + x.2)
  | 5 => (x.1 + x.2,x.1)

def recoloring (i : Fin 6) : Color →ₗ[ZMod 2] Color where
  toFun := recolor i
  map_add' := (by decide : ∀ (i : Fin 6) (x y : Color), recolor i (x+y) = recolor i x + recolor i y) i
  map_smul' := by
    intro a x
    exact (by decide : ∀ (i : Fin 6) (a : ZMod 2) (x : Color), recolor i (a • x) = a • recolor i x) i a x

theorem recolor_nz (i : Fin 6) (x : Color) (hx : x ≠ 0) : recoloring i x ≠ 0 :=
  (by decide : ∀ (j : Fin 6) (a : Color), a ≠ 0 → recolor j a ≠ 0) i x hx

private theorem match_one (a b : Color) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ i : Fin 6, recoloring i a = b :=
  (by decide : ∀ a b : Color, a ≠ 0 → b ≠ 0 → ∃ i : Fin 6, recolor i a = b) a b ha hb

set_option maxRecDepth 4096 in
private theorem match_two (a b x y : Color) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    ∃ i : Fin 6, recoloring i a = x ∧ recoloring i b = y  := by
  have h : ∀ s : (Color × Color) × (Color × Color),
      (s.1.1 ≠ 0 ∧ s.1.2 ≠ 0 ∧ s.1.1 ≠ s.1.2 ∧ s.2.1 ≠ 0 ∧ s.2.2 ≠ 0 ∧ s.2.1 ≠ s.2.2) →
        ∃ i : Fin 6, recolor i s.1.1 = s.2.1 ∧ recolor i s.1.2 = s.2.2 := by decide
  exact h ((a,b),(x,y)) ⟨ha,hb,hab,hx,hy,hxy⟩

private theorem double_color (a : Color) : a + a = 0 := (by decide : ∀ x : Color, x+x=0) a

omit [Fintype E] in
/-- Across cuts of size zero, two or three the boundary colors match up
after a single global permutation. A singleton boundary cannot sum to zero. -/
theorem match_boundary (S : Finset E) (c d : E → Color) (hn : S.card ≤ 3)
    (hcn : ∀ e, c e ≠ 0) (hdn : ∀ e, d e ≠ 0) (hc : ∑ e ∈ S, c e = 0)
    (hd : ∑ e ∈ S, d e = 0) : ∃ i : Fin 6, ∀ e ∈ S, recoloring i (d e) = c e := by
  classical
  have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcard with h | h | h | h
  · obtain rfl := card_eq_zero.mp h
    exact ⟨0,by simp⟩
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    exact False.elim (hcn a (by simpa using hc))
  · obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp h
    simp [hab] at hc hd
    obtain ⟨i,hi⟩ := match_one (d a) (c a) (hdn a) (hcn a)
    have hb : recoloring i (d b) = c b := by
      have hm := congrArg (recoloring i) hd
      rw [map_add, map_zero, hi] at hm
      exact add_left_cancel (hm.trans hc.symm)
    exact ⟨i,by simp [hi,hb]⟩
  · obtain ⟨a,b,z,hab,haz,hbz,rfl⟩ := card_eq_three.mp h
    simp [hab,haz,hbz] at hc hd
    have distinct (f : E → Color) (hf : ∀ e, f e ≠ 0) (hs : f a + (f b + f z) = 0) :
        f a ≠ f b := by
      intro hh
      rw [hh,← add_assoc, double_color, zero_add] at hs
      exact hf z hs
    obtain ⟨i,hi,hj⟩ := match_two (d a) (d b) (c a) (c b) (hdn _) (hdn _)
      (distinct d hdn hd) (hcn _) (hcn _) (distinct c hcn hc)
    have hz : recoloring i (d z) = c z := by
      have hm := congrArg (recoloring i) hd
      simp only [map_add,map_zero,hi,hj] at hm
      exact add_left_cancel (add_left_cancel (hm.trans hc.symm))
    exact ⟨i,by simp [hi,hj,hz]⟩

end FourFlow

namespace FourFlow
open Finset OMA.S_opg_4_flow_conjecture
variable {V E : Type} [DecidableEq V] [Fintype E]

def crossingEdges (tail head : E → V) (U : Finset V) : Finset E :=
  univ.filter (fun e => decide (head e ∈ U) ≠ decide (tail e ∈ U))

private theorem sum_column (U : Finset V) (u v : V) :
    (∑ x ∈ U, column u v x) =
      if decide (v ∈ U) ≠ decide (u ∈ U) then 1 else 0 := by
  classical
  have hs (y : V) : (∑ x ∈ U, (Pi.single y (1 : ZMod 2)) x) = if y ∈ U then 1 else 0 := by
    simp [Pi.single_apply]
  simp only [column, Pi.sub_apply, sum_sub_distrib, hs]
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu,hv]

theorem shore_sum (tail head : E → V) (U : Finset V) (c : E → Color) :
    (∑ v ∈ U, law tail head c v) = ∑ e ∈ crossingEdges tail head U, c e := by
  classical
  simp only [law]
  rw [sum_comm, crossingEdges, sum_filter]
  apply sum_congr rfl
  intro e _
  rw [← sum_smul, sum_column]
  split <;> simp

private theorem same_law (tail head : E → V) (v : V) (c d : E → Color)
    (h : ∀ e, (tail e = v ∨ head e = v) → c e = d e) :
    law tail head c v = law tail head d v := by
  classical
  apply sum_congr rfl
  intro e _
  by_cases ht : tail e = v
  · rw [h e (Or.inl ht)]
  by_cases hh : head e = v
  · rw [h e (Or.inr hh)]
  simp [column_apply, inc, ht, hh]

theorem glue_shores [Fintype V] (tail head : E → V) (U : Finset V) (hs : cutSize tail head U ≤ 3)
    (hL : ColorsOn tail head (U : Set V)) (hR : ColorsOn tail head (U : Set V)ᶜ) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f := by
  classical
  obtain ⟨c,hcn,hc⟩ := hL
  obtain ⟨d,hdn,hd⟩ := hR
  let S := crossingEdges tail head U
  have hcs : ∑ e ∈ S, c e = 0 :=
    (shore_sum tail head U c).symm.trans (sum_eq_zero fun v hv => hc v hv)
  have hcomp : crossingEdges tail head Uᶜ = S := by
    ext e
    by_cases hh : head e ∈ U <;> by_cases ht : tail e ∈ U <;> simp [S,crossingEdges,hh,ht]
  have hds : ∑ e ∈ S, d e = 0 := by
    rw [← hcomp, ← shore_sum]
    exact sum_eq_zero (fun v hv => hd v (Finset.mem_compl.mp hv))
  obtain ⟨i,hm⟩ := match_boundary S c d hs hcn hdn hcs hds
  let a (e : E) := recoloring i (d e)
  let f (e : E) := if tail e ∈ U then c e else a e
  have hda (v : V) (hv : v ∉ U) : law tail head a v = 0 := by
    have hz := congrArg (recoloring i) (hd v hv)
    simpa only [law,map_sum,map_smul,map_zero,a] using hz
  apply (flow_iff_colors tail head).mpr
  refine ⟨f,?_,?_⟩
  · intro e
    by_cases ht : tail e ∈ U
    · simpa [f,ht] using hcn e
    · simpa [f,ht,a] using recolor_nz i (d e) (hdn e)
  · intro v _
    by_cases hv : v ∈ U
    · apply (same_law tail head v f c ?_).trans (hc v hv)
      intro e he
      by_cases ht : tail e ∈ U
      · simp [f,ht]
      · have hh : head e ∈ U := by rcases he with he | he <;> simp_all
        exact (show f e = a e by simp [f,ht]).trans
          (hm e (by simp [S,crossingEdges,hh,ht]))
    · apply (same_law tail head v f a ?_).trans (hda v hv)
      intro e he
      by_cases ht : tail e ∈ U
      · have hh : head e ∉ U := by rcases he with he | he <;> simp_all
        exact (show f e = c e by simp [f,ht]).trans
          (hm e (by simp [S,crossingEdges,hh,ht])).symm
      · simp [f,ht]

/-- Local conservation on each shore is sufficient when at most three
edges cross. Boundary colors on the two sides need not be prescribed. -/
theorem flow_iff_shores [Fintype V] (tail head : E → V) (U : Finset V) (hs : cutSize tail head U ≤ 3) :
    (∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f) ↔
      ColorsOn tail head (U : Set V) ∧ ColorsOn tail head (U : Set V)ᶜ := by
  constructor
  · intro h
    obtain ⟨c,hn,hc⟩ := (flow_iff_colors tail head).mp h
    exact ⟨⟨c,hn,fun v _ => hc v trivial⟩, ⟨c,hn,fun v _ => hc v trivial⟩⟩
  · rintro ⟨hl,hr⟩
    exact glue_shores tail head U hs hl hr

end FourFlow

namespace FourFlow
open Finset OMA.S_opg_4_flow_conjecture
variable {V E W : Type} [DecidableEq V]

/-- Keep the chosen shore and identify its complement to one vertex. -/
def collapse (U : Finset V) (x : V) : Option {v : V // v ∈ U} :=
  if hx : x ∈ U then some ⟨x,hx⟩ else none

@[simp] theorem collapse_some (U : Finset V) (x : V) (w : {v : V // v ∈ U}) :
    collapse U x = some w ↔ x = w.val := by
  by_cases hx : x ∈ U <;> simp [collapse,hx,Subtype.ext_iff]
  exact fun he => hx (he ▸ w.property)

@[simp] theorem collapse_none (U : Finset V) (x : V) : collapse U x = none ↔ x ∉ U := by
  by_cases hx : x ∈ U <;> simp [collapse,hx]

private theorem collapse_col_some (U : Finset V) (a b : V) (w : {v : V // v ∈ U}) :
    column (collapse U a) (collapse U b) (some w) = column a b w.val := by
  simp only [column_apply,inc,collapse_some]

theorem collapse_flow_iff [Fintype E] [Fintype V] (tail head : E → V) (U : Finset V) :
    (∃ f : E → ℤ, IsNowhereZeroFlow (collapse U ∘ tail) (collapse U ∘ head) 4 f) ↔
       ColorsOn tail head (U : Set V) := by
  classical
  rw [flow_iff_colors]
  have hcalc (c : E → Color) (w : {v : V // v ∈ U}) :
      law (collapse U ∘ tail) (collapse U ∘ head) c (some w) = law tail head c w.val := by
    simp only [law,Function.comp_apply,collapse_col_some]
  constructor
  · rintro ⟨c,hn,hc⟩
    exact ⟨c,hn,fun v hv => (hcalc c ⟨v,hv⟩).symm.trans (hc _ trivial)⟩
  · rintro ⟨c,hn,hc⟩
    refine ⟨c,hn,?_⟩
    intro v _
    have hsome (w : {v : V // v ∈ U}) :
        law (collapse U ∘ tail) (collapse U ∘ head) c (some w) = 0 := (hcalc c w).trans (hc _ w.property)
    cases v with
    | some w => exact hsome w
    | none =>
      have htot := shore_sum (collapse U ∘ tail) (collapse U ∘ head) univ c
      have hz : crossingEdges (collapse U ∘ tail) (collapse U ∘ head) univ = ∅ := by
        ext e; simp [crossingEdges]
      rw [hz, sum_empty, Fintype.sum_option] at htot
      simpa only [hsome, sum_const_zero, add_zero] using htot

theorem flow_iff_contractions [Fintype E] [Fintype V] (tail head : E → V) (U : Finset V)
    (hs : cutSize tail head U ≤ 3) :
    (∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f) ↔
      (∃ f : E → ℤ, IsNowhereZeroFlow (collapse U ∘ tail) (collapse U ∘ head) 4 f) ∧
      (∃ f : E → ℤ, IsNowhereZeroFlow (collapse Uᶜ ∘ tail) (collapse Uᶜ ∘ head) 4 f) := by
  rw [flow_iff_shores tail head U hs, collapse_flow_iff, collapse_flow_iff]
  simp only [Finset.coe_compl]

omit [DecidableEq V] in
theorem bridgeless_image (π : V → W) (tail head : E → V) (hb : Bridgeless tail head) :
    Bridgeless (π ∘ tail) (π ∘ head) := by
  intro e
  apply Relation.ReflTransGen.lift π _ _ _ (hb e)
  rintro a b ⟨j,hj,hj'⟩
  refine ⟨j,hj,?_⟩
  rcases hj' with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨congrArg π h1,congrArg π h2⟩
  · exact Or.inr ⟨congrArg π h1,congrArg π h2⟩

omit [DecidableEq V] in
/-- A connected vertex set pulls back to a connected set under a contraction
with connected fibers. A quotient walk is lifted one edge at a time. -/
theorem preimage_connected (π : V → W) (tail head : E → V)
    (hfib : ∀ w, InducesConnected tail head {v | π v = w})
    (B : Set W) (hB : InducesConnected (π ∘ tail) (π ∘ head) B) :
    InducesConnected tail head (π ⁻¹' B) := by
  intro x hx y hy
  let edge (u v : V) := π u ∈ B ∧ π v ∈ B ∧ EdgeBetween tail head {u} {v}
  have inFiber (w : W) (hw : w ∈ B) (a b : V) (ha : π a = w) (hb : π b = w) :
      Relation.ReflTransGen edge a b := by
    apply Relation.ReflTransGen.mono _ a b (hfib w a ha b hb)
    rintro i j ⟨hi,hj,hij⟩
    exact ⟨(show π i = w from hi) ▸ hw,(show π j = w from hj) ▸ hw,hij⟩
  have lift (w : W) (hw : Relation.ReflTransGen
      (fun u v => u ∈ B ∧ v ∈ B ∧ EdgeBetween (π ∘ tail) (π ∘ head) {u} {v}) (π x) w) :
      ∀ z, π z = w → Relation.ReflTransGen edge x z := by
    induction hw with
    | refl => exact fun z hz => inFiber (π x) hx x z rfl hz
    | @tail i j _ he ih =>
      intro z hz
      obtain ⟨hi,hj,k,he⟩ := he
      have ends : ∃ a b : V, π a = i ∧ π b = j ∧ EdgeBetween tail head {a} {b} := by
        rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact ⟨tail k,head k,ha,hb,k,Or.inl ⟨rfl,rfl⟩⟩
        · exact ⟨head k,tail k,hb,ha,k,Or.inr ⟨rfl,rfl⟩⟩
      obtain ⟨a,b,ha,hb,hab⟩ := ends
      have hab' : edge a b := ⟨ha ▸ hi,hb ▸ hj,hab⟩
      exact ((ih a ha).tail hab').trans (inFiber j hj b z hb hz)
  exact lift (π y) (hB (π x) hx (π y) hy) y rfl

omit [DecidableEq V] in
theorem minor_pullback {P : Type} (π : V → W) (tail head : E → V) (H : SimpleGraph P)
    (hs : Function.Surjective π) (hfib : ∀ w, InducesConnected tail head {v | π v = w})
    (hm : HasMinor (π ∘ tail) (π ∘ head) H) : HasMinor tail head H := by
  obtain ⟨B,hB,hd,hc,he⟩ := hm
  refine ⟨fun p => π ⁻¹' B p,?_,?_,?_,?_⟩
  · intro p
    obtain ⟨w,hw⟩ := hB p
    obtain ⟨v,hv⟩ := hs w
    exact ⟨v,show π v ∈ B p by rwa [hv]⟩
  · intro p q hpq
    exact (hd p q hpq).preimage π
  · intro p
    exact preimage_connected π tail head hfib _ (hc p)
  · intro p q hpq
    exact he p q hpq

theorem collapse_minor_free [Fintype V] {P : Type} (tail head : E → V) (U : Finset V) (H : SimpleGraph P)
    (hU : (Uᶜ : Finset V).Nonempty) (hconn : InducesConnected tail head ((U : Set V)ᶜ))
    (hfree : ¬ HasMinor tail head H) :
    ¬ HasMinor (collapse U ∘ tail) (collapse U ∘ head) H := by
  apply mt (minor_pullback (collapse U) tail head H ?_ ?_) hfree
  · intro w
    cases w with
    | none =>
      obtain ⟨v,hv⟩ := hU
      exact ⟨v,collapse_none U v |>.mpr (mem_compl.mp hv)⟩
    | some w => exact ⟨w.val,(collapse_some U _ _).mpr rfl⟩
  · intro w
    cases w with
    | none =>
      have he : {v : V | collapse U v = none} = (U : Set V)ᶜ := by ext; simp
      rwa [he]
    | some w =>
      intro a ha b hb
      have ha' := (collapse_some U a w).mp ha
      have hb' := (collapse_some U b w).mp hb
      rw [ha',hb']

end FourFlow

namespace FourFlow
open Finset OMA.S_opg_4_flow_conjecture
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

/-- Neither side of a bond of size at most three can have two or more
vertices. This permits three-edge cuts isolating a single cubic vertex. -/
def CoreGraph (tail head : E → V) : Prop :=
  ∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card →
    InducesConnected tail head (U : Set V) → InducesConnected tail head (U : Set V)ᶜ →
      4 ≤ cutSize tail head U

/-- Every bridgeless excluded-minor class reduces to graphs without a
nontrivial bond of size at most three. Each contraction strictly reduces
the vertex count, preserves bridgelessness and cannot create the excluded minor. -/
theorem reduce_to_core {P : Type} (H : SimpleGraph P)
    (hcore : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
      Bridgeless t h → ¬ HasMinor t h H → CoreGraph t h →
        ∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f) :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
      Bridgeless t h → ¬ HasMinor t h H → ∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f := by
  classical
  have claim (n : ℕ) : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
      Fintype.card V = n → Bridgeless t h → ¬ HasMinor t h H →
        ∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ _ t h hsize hb hf
      by_cases hcase : CoreGraph t h
      · exact hcore V E t h hb hf hcase
      unfold CoreGraph at hcase
      push Not at hcase
      obtain ⟨U,hu,hv,hl,hr,hs⟩ := hcase
      have one (S : Finset V) (hS : 2 ≤ Sᶜ.card)
          (hconn : InducesConnected t h (S : Set V)ᶜ) :
          ∃ f : E → ℤ, IsNowhereZeroFlow (collapse S ∘ t) (collapse S ∘ h) 4 f := by
        let W := Option {v : V // v ∈ S}
        have hlt : Fintype.card W < n := by
          have hadd := Finset.card_add_card_compl S
          rw [show Fintype.card W = S.card + 1 by simp [W,Fintype.card_option]]
          omega
        apply ih _ hlt W E (collapse S ∘ t) (collapse S ∘ h) rfl
        · exact bridgeless_image (collapse S) t h hb
        · exact collapse_minor_free t h S H (card_pos.mp (by omega)) hconn hf
      apply (flow_iff_contractions t h U (by omega)).mpr
      exact ⟨one U hv hr, one Uᶜ (by simpa using hu) (by simpa using hl)⟩
  intro V E _ _ _ t h hb hf
  exact claim (Fintype.card V) V E t h rfl hb hf

def incident (t h : E → V) (v : V) : Finset E :=
  univ.filter (fun e => t e = v ∨ h e = v)

def LooplessCubic (t h : E → V) : Prop := (∀ e, t e ≠ h e) ∧ ∀ v, (incident t h v).card = 3

def ThreeEdgeColorable (t h : E → V) : Prop :=
  ∃ c : E → Fin 3, ∀ v, Set.InjOn c (incident t h v : Set E)

omit [Fintype V] in
private theorem law_eq_incident (t h : E → V) (c : E → Color) (v : V) (hl : ∀ e, t e ≠ h e) :
    law t h c v = ∑ e ∈ incident t h v, c e := by
  classical
  rw [law,incident,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases ht : t e = v <;> by_cases hh : h e = v
  · exact False.elim (hl e (ht.trans hh.symm))
  all_goals simp [column_apply,inc,ht,hh]

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem sum_three_iff_injective (S : Finset E) (hS : S.card = 3) (c : E → Color)
    (hn : ∀ e, c e ≠ 0) : (∑ e ∈ S, c e = 0) ↔ Set.InjOn c (S : Set E) := by
  classical
  obtain ⟨a,b,z,hab,haz,hbz,rfl⟩ := card_eq_three.mp hS
  have h3 : ∀ s : Color × Color × Color, (s.1 ≠ 0 ∧ s.2.1 ≠ 0 ∧ s.2.2 ≠ 0) →
      (s.1 + (s.2.1 + s.2.2) = 0 ↔ s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2) := by decide
  rw [sum_insert (by simp [hab,haz]), sum_insert (by simp [hbz]), sum_singleton,
    h3 (c a,c b,c z) ⟨hn a,hn b,hn z⟩]
  constructor
  · rintro ⟨h1,h2,h3⟩ x hx y hy hxy
    simp only [Finset.mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
  · intro hc
    have ha : a ∈ (({a,b,z} : Finset E) : Set E) := by simp
    have hb : b ∈ (({a,b,z} : Finset E) : Set E) := by simp
    have hz : z ∈ (({a,b,z} : Finset E) : Set E) := by simp
    exact ⟨fun he => hab (hc ha hb he), fun he => haz (hc ha hz he), fun he => hbz (hc hb hz he)⟩

omit [Fintype V] in
/-- In a loopless cubic multigraph a nowhere-zero four-flow amounts to a
proper three-edge-coloring, including for labelled parallel edges. -/
theorem cubic_flow_iff (t h : E → V) (hc : LooplessCubic t h) :
    (∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f) ↔ ThreeEdgeColorable t h := by
  classical
  let eqv : Fin 3 ≃ {c : Color // c ≠ 0} :=
    Fintype.equivOfCardEq (by decide : Fintype.card (Fin 3) = Fintype.card {c : Color // c ≠ 0})
  rw [flow_iff_colors]
  constructor
  · rintro ⟨c,hn,hbal⟩
    let g (e : E) : Fin 3 := eqv.symm ⟨c e,hn e⟩
    refine ⟨g,?_⟩
    intro v
    have hv := hbal v trivial
    rw [law_eq_incident t h c v hc.1] at hv
    have hinj := (sum_three_iff_injective _ (hc.2 v) c hn).mp hv
    intro x hx y hy hp
    have he : (⟨c x,hn x⟩ : {z : Color // z ≠ 0}) = ⟨c y,hn y⟩ := eqv.symm.injective hp
    exact hinj hx hy (congrArg Subtype.val he)
  · rintro ⟨g,hg⟩
    let c (e : E) : Color := (eqv (g e)).val
    have hn (e : E) : c e ≠ 0 := (eqv (g e)).property
    refine ⟨c,hn,?_⟩
    intro v _
    rw [law_eq_incident t h c v hc.1]
    apply (sum_three_iff_injective _ (hc.2 v) c hn).mpr
    intro x hx y hy hc
    apply hg v hx hy
    exact eqv.injective (Subtype.ext hc)

end FourFlow

namespace FourFlow
open Finset OMA.S_opg_4_flow_conjecture
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

omit [Fintype V] in
/-- Even total degrees allow a unit flow on every edge. -/
theorem unit_flow_of_even (t h : E → V)
    (he : ∀ v, Even ((univ.filter (fun e => h e = v)).card + (univ.filter (fun e => t e = v)).card)) :
    ∃ f : E → ℤ, Balance t h f ∧ ∀ e, f e = 1 ∨ f e = -1 := by
  have hu : EvenEdges t h univ := (even_iff_degree ..).mpr he
  obtain ⟨f,hb,hn,_⟩ := orient_edges t h univ hu
  exact ⟨f,hb,fun e => hn e (mem_univ e)⟩

/-- Sufficient remaining assertions for any fixed excluded minor H. Hitting
odd cuts is required only in the noncubic core, after the even-degree and
two-edge-disjoint-spanning-subgraphs cases have been discharged. -/
theorem excluded_minor_of_two_core_cases {P : Type} (H : SimpleGraph P)
    (hc : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
      Bridgeless t h → ¬ HasMinor t h H → CoreGraph t h → LooplessCubic t h → ThreeEdgeColorable t h)
    (hn : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
      Bridgeless t h → ¬ HasMinor t h H → CoreGraph t h → ¬ LooplessCubic t h →
      (∃ v, Odd ((univ.filter (fun e => h e = v)).card + (univ.filter (fun e => t e = v)).card)) →
      (¬ ∃ S T : Finset E, Disjoint S T ∧ Connects t h S ∧ Connects t h T) →
      ∃ A : Finset E,
        (∀ v, Even ((A.filter (fun e => h e = v)).card + (A.filter (fun e => t e = v)).card)) ∧
        ∀ U : Finset V, Odd (cutSize t h U) → ∃ e ∈ A, decide (h e ∈ U) ≠ decide (t e ∈ U)) :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
      Bridgeless t h → ¬ HasMinor t h H → ∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f := by
  classical
  apply reduce_to_core H
  intro V E _ _ _ t h hb hm hcore
  by_cases h3 : LooplessCubic t h
  · exact (cubic_flow_iff _ _ h3).mpr (hc V E t h hb hm hcore h3)
  by_cases htrees : ∃ S T : Finset E, Disjoint S T ∧ Connects t h S ∧ Connects t h T
  · obtain ⟨S,T,hd,hs,ht⟩ := htrees
    exact flow_of_disjoint_connected t h S T hd hs ht
  by_cases hall : ∀ v, Even ((univ.filter (fun e => h e = v)).card + (univ.filter (fun e => t e = v)).card)
  · obtain ⟨f,hf,hu⟩ := unit_flow_of_even t h hall
    refine ⟨f,?_,(balance_iff t h f).mp hf⟩
    intro e
    rcases hu e with hh | hh <;> simp [hh]
  · push Not at hall
    obtain ⟨v,hv⟩ := hall
    exact (flow_iff_hits_odd_cuts ..).mpr (hn V E t h hb hm hcore h3 ⟨v,Nat.not_even_iff_odd.mp hv⟩ htrees)

end FourFlow

#print axioms FourFlow.sign_even
#print axioms FourFlow.flow_iff_two_even
#print axioms FourFlow.flow_iff_hits_odd_cuts
#print axioms FourFlow.flow_of_disjoint_connected
#print axioms FourFlow.flow_iff_contractions
#print axioms FourFlow.minor_pullback
#print axioms FourFlow.reduce_to_core
#print axioms FourFlow.cubic_flow_iff
#print axioms FourFlow.excluded_minor_of_two_core_cases
