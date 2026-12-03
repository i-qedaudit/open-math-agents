import OMAReductions.R_opg_4_flow_conjecture_R1
import Mathlib

/-!
# Tutte's four-flow conjecture via small edge cuts

Credit: @i-qedaudit

Use labelled multigraphs with the conventions in the parent statement. A bond
is a cut with connected shores. Only bonds with at least two vertices on each
side are used for contraction. Contracting a connected shore to one vertex
preserves bridgelessness and excluded minors and strictly reduces vertex count.
The small graphs must be included because contractions can cross the parent's
ten-vertex threshold.

H1 is the loopless cubic case, with a proper coloring by three colors.
H2 is confined to noncubic graphs with an odd-degree vertex and no pair of
edge-disjoint connected spanning subgraphs. It asks for a single even edge
set meeting every odd cut. The binary-to-integer lifting, odd-cut criterion,
spanning-subgraph case and low-cut gluing are all proved below. Neither
hypothesis assumes a four-flow.

Source: https://www.openproblemgarden.org/op/4_flow_conjecture
Cubic-case references: Robertson, Seymour and Thomas (1997),
https://doi.org/10.1006/jctb.1997.1752 and Inoue et al., apex case (2026),
https://arxiv.org/abs/2608.22870 .
Standalone equivalences and theorems:
https://github.com/i-qedaudit/open-math-agents/blob/ab13805b07ae8b184a6d2534bb65dd4518144c37/research/tutte-four-flow.lean
-/

namespace OMA.R_opg_4_flow_conjecture_R1_H2_R2

open Finset OMA.S_opg_4_flow_conjecture

/-- Orient a prescribed even multigraph by splicing incident pairs. -/
private lemma balanced_signing {V E : Type} [DecidableEq V] (s : Finset E) (F : E → V → ℤ)
    (hedge : ∀ e ∈ s, ∃ u w : V, F e = fun x => (if w = x then 1 else 0) - (if u = x then 1 else 0))
    (heven : ∀ x, (∑ e ∈ s, F e x) % 2 = 0) :
    ∃ f : E → ℤ, (∀ e ∈ s, f e = 1 ∨ f e = -1) ∧
      ∀ x, ∑ e ∈ s, f e * F e x = 0 := by
  let inc (u w x : V) : ℤ := (if w = x then 1 else 0) - (if u = x then 1 else 0)
  have splice (u v a b : V) (h : inc a b v ≠ 0) :
      ∃ w : V, ∃ z : ℤ, (z = 1 ∨ z = -1) ∧
        ∀ x, inc u w x = inc u v x + z * inc a b x := by
    by_cases ha : a = v
    · subst a
      exact ⟨b, 1, Or.inl rfl, fun x => by simp only [inc, one_mul]; ring⟩
    · have hb : b = v := by by_contra hb; simp [inc, ha, hb] at h
      subst b
      exact ⟨a, -1, Or.inr rfl, fun x => by simp only [inc]; ring⟩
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
    have hF0 (x : V) : F e x = 0 := by simp [huv]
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
  · have hin : F e v = 1 := by simp [huv, huv']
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

/-- The two even binary supports give signed circulations g,h and the integer flow g + 2h.
Conversely orient the odd support of f by g and take the odd support of (f - g)/2. -/
private lemma binary_integers {V E : Type} [DecidableEq V] [Fintype E] (start finish : E → V) :
    (∃ f : E → ℤ, IsNowhereZeroFlow start finish 4 f) ↔
      ∃ c : E → ZMod 2 × ZMod 2, (∀ e, c e ≠ 0) ∧
        ∀ v, ∑ e, ((if finish e = v then (1 : ZMod 2) else 0) - (if start e = v then 1 else 0)) • c e = 0 := by
  classical
  let inc (u w x : V) : ℤ := (if w = x then 1 else 0) - (if u = x then 1 else 0)
  let Balance (tail head : E → V) (f : E → ℤ) : Prop :=
    ∀ x, ∑ e, f e * inc (tail e) (head e) x = 0
  let EvenEdges (tail head : E → V) (A : Finset E) : Prop :=
    ∀ x, (∑ e ∈ A, inc (tail e) (head e) x) % 2 = 0
  let TwoEvenCovers (tail head : E → V) : Prop :=
    ∃ A B : Finset E, EvenEdges tail head A ∧ EvenEdges tail head B ∧
      ∀ e, e ∈ A ∨ e ∈ B
  have balance_iff (tail head : E → V) (f : E → ℤ) :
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
  have orient_edges (tail head : E → V) (A : Finset E) (hA : EvenEdges tail head A) :
      ∃ g : E → ℤ, Balance tail head g ∧
        (∀ e ∈ A, g e = 1 ∨ g e = -1) ∧ (∀ e ∉ A, g e = 0) := by
    classical
    obtain ⟨a,ha,hs⟩ := balanced_signing A (fun e => inc (tail e) (head e))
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
  have sum_of_balanced (tail head : E → V) (a b : E → ℤ)
      (ha : Balance tail head a) (hb : Balance tail head b) :
      Balance tail head (fun e => a e + 2 * b e) := by
    intro x
    calc
      ∑ e, (a e + 2 * b e) * inc (tail e) (head e) x =
        ∑ e, (a e * inc (tail e) (head e) x + 2 * (b e * inc (tail e) (head e) x)) :=
        sum_congr rfl (fun _ _ => by ring)
      _ = 0 := by rw [sum_add_distrib, ← mul_sum, ha x, hb x]; norm_num
  have flow_of_cover (tail head : E → V) (h : TwoEvenCovers tail head) :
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
  let oddEdges (f : E → ℤ) : Finset E := univ.filter (fun e => f e % 2 = 1)
  have odd_even (tail head : E → V) (f : E → ℤ) (hf : Balance tail head f) :
      EvenEdges tail head (oddEdges f) := by
    intro x
    dsimp only [oddEdges]
    rw [sum_filter]
    have h := Int.ModEq.sum (s := (univ : Finset E))
      (f := fun e => if f e % 2 = 1 then inc (tail e) (head e) x else 0)
      (g := fun e => f e * inc (tail e) (head e) x) (n := 2) (by
        intro e _
        have hmod : (if f e % 2 = 1 then (1 : ℤ) else 0) ≡ f e [ZMOD 2] := by
          unfold Int.ModEq; split <;> omega
        simpa [ite_mul] using hmod.mul_right (inc (tail e) (head e) x))
    rw [hf x] at h
    exact h
  have cover_of_flow (tail head : E → V) (f : E → ℤ)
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
  have flow_iff_two_even (tail head : E → V) :
      (∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f) ↔ TwoEvenCovers tail head :=
    ⟨fun ⟨f,hf⟩ => cover_of_flow tail head f hf, flow_of_cover tail head⟩
  let column (u v : V) : V → ZMod 2 := Pi.single v 1 - Pi.single u 1
  have column_apply (u v x : V) : column u v x = (inc u v x : ZMod 2) := by
    by_cases hu : u = x <;> by_cases hv : v = x <;>
      simp [column,inc,hu,hv,eq_comm]
  have even_iff_boundary (tail head : E → V) (A : Finset E) :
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
  let law (tail head : E → V) (c : E → (ZMod 2 × ZMod 2)) (v : V) : (ZMod 2 × ZMod 2) :=
    ∑ e, column (tail e) (head e) v • c e
  let ColorsOn (tail head : E → V) (U : Set V) : Prop :=
    ∃ c : E → (ZMod 2 × ZMod 2), (∀ e, c e ≠ 0) ∧ ∀ v ∈ U, law tail head c v = 0
  have bits (x : ZMod 2) : x = 0 ∨ x = 1 :=
    (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x
  have support_iff (tail head : E → V) (g : E → ZMod 2) :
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
  let signBit (A : Finset E) (e : E) : ZMod 2 := if e ∈ A then 1 else 0
  have flow_iff_colors (tail head : E → V) :
      (∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f) ↔ ColorsOn tail head Set.univ := by
    classical
    rw [flow_iff_two_even]
    constructor
    · rintro ⟨A,B,hA,hB,hcover⟩
      let c (e : E) : (ZMod 2 × ZMod 2) := (signBit A e, signBit B e)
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
  have col (u w x : V) : column u w x = ((if w = x then (1 : ZMod 2) else 0) -
      (if u = x then 1 else 0)) := by
    by_cases hu : u = x <;> by_cases hw : w = x <;> simp [column_apply,inc,hu,hw]
  simpa only [ColorsOn, law, col, Set.mem_univ, forall_const] using flow_iff_colors start finish

/-- The columns on an edge set span a specified parity boundary exactly when
all linear forms vanishing on those columns also vanish on the boundary.
The annihilating forms are unions of connected components. -/
private lemma flow_from_structural_witness {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (t h : E → V)
    (hw : (∃ A : Finset E,
      (∀ v, Even ((A.filter (fun e => h e = v)).card + (A.filter (fun e => t e = v)).card)) ∧
      ∀ U : Finset V, Odd ((univ.filter (fun e => decide (h e ∈ U) ≠ decide (t e ∈ U))).card) →
        ∃ e ∈ A, decide (h e ∈ U) ≠ decide (t e ∈ U)) ∨ (∃ S T : Finset E, Disjoint S T ∧ (∀ u v : V, Relation.ReflTransGen
          (fun x y => ∃ e ∈ S, (t e = x ∧ h e = y) ∨ (t e = y ∧ h e = x)) u v) ∧ (∀ u v : V, Relation.ReflTransGen
          (fun x y => ∃ e ∈ T, (t e = x ∧ h e = y) ∨ (t e = y ∧ h e = x)) u v))) :
    ∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f := by
  classical
  let inc (u w x : V) : ℤ := (if w = x then 1 else 0) - (if u = x then 1 else 0)
  let EvenEdges (tail head : E → V) (A : Finset E) : Prop :=
    ∀ x, (∑ e ∈ A, inc (tail e) (head e) x) % 2 = 0
  let column (u v : V) : V → ZMod 2 := Pi.single v 1 - Pi.single u 1
  have column_apply (u v x : V) : column u v x = (inc u v x : ZMod 2) := by
    by_cases hu : u = x <;> by_cases hv : v = x <;>
      simp [column,inc,hu,hv,eq_comm]
  have even_iff_boundary (tail head : E → V) (A : Finset E) :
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
  let QuotientEven (tail head : E → V) (A : Finset E) : Prop :=
    ∀ p : V → ZMod 2, (∀ e ∈ A, p (head e) = p (tail e)) →
      ∑ e, (p (head e) - p (tail e)) = 0
  have bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
    exact (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x
  have extend_even (tail head : E → V) (A : Finset E) (h : QuotientEven tail head A) :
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
  let cutSize (tail head : E → V) (U : Finset V) : ℕ :=
    (univ.filter (fun e => decide (head e ∈ U) ≠ decide (tail e ∈ U))).card
  let bitOf (U : Finset V) (x : V) : ZMod 2 := if x ∈ U then 1 else 0
  have bit_cut_sum (tail head : E → V) (U : Finset V) :
      (∑ e, (bitOf U (head e) - bitOf U (tail e))) = (cutSize tail head U : ZMod 2) := by
    classical
    dsimp only [cutSize]
    rw [show ∀ S : Finset E, (S.card : ZMod 2) = ∑ _e ∈ S, (1 : ZMod 2) by simp, sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases hh : head e ∈ U <;> by_cases ht : tail e ∈ U <;> simp [bitOf,hh,ht]
  have quotient_even_iff_cuts [Fintype V] (tail head : E → V) (A : Finset E) :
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
  have even_iff_degree (tail head : E → V) (A : Finset E) :
      EvenEdges tail head A ↔ ∀ v, Even ((A.filter (fun e => head e = v)).card +
        (A.filter (fun e => tail e = v)).card) := by
    classical
    dsimp only [EvenEdges]
    apply forall_congr'
    intro v
    have h (j : E → V) : (∑ e ∈ A, if j e = v then (1 : ℤ) else 0) =
        ((A.filter (fun e => j e = v)).card : ℤ) := by rw [← sum_filter]; simp
    simp only [inc, sum_sub_distrib, h, Nat.even_iff]
    omega
  let Connects (tail head : E → V) (S : Finset E) : Prop :=
    ∀ u v : V, Relation.ReflTransGen
      (fun x y => ∃ e ∈ S, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) u v
  have quotient_even_of_connects (tail head : E → V) (S : Finset E)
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
  have col (e : E) (v : V) : ((if h e = v then (1 : ZMod 2) else 0) - (if t e = v then 1 else 0)) = column (t e) (h e) v := by
    by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [column_apply,inc,ht,hh]
  have cover_flow (A B : Finset E) (ha : EvenEdges t h A) (hb : EvenEdges t h B) (hc : ∀ e, e ∈ A ∨ e ∈ B) :
      ∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f := by
    let bit (S : Finset E) (e : E) : ZMod 2 := if e ∈ S then 1 else 0
    have eqsum (S : Finset E) (hS : EvenEdges t h S) (v : V) : (∑ e, ((if h e = v then (1 : ZMod 2) else 0) - (if t e = v then 1 else 0)) * bit S e) = 0 := by
      have hz := congrFun ((even_iff_boundary t h S).mp hS) v
      simp only [Finset.sum_apply,Pi.zero_apply] at hz
      calc
        _ = ∑ e, if e ∈ S then column (t e) (h e) v else 0 := by
          apply sum_congr rfl
          intro e _
          by_cases he : e ∈ S <;> simp [he,bit,col]
        _ = ∑ e ∈ S, column (t e) (h e) v := by rw [← sum_filter]; simp
        _ = 0 := hz
    apply (binary_integers t h).mpr
    refine ⟨fun e => (bit A e,bit B e),?_,?_⟩
    · intro e hz
      rcases hc e with he | he
      · have hh := congrArg Prod.fst hz; simp [bit,he] at hh
      · have hh := congrArg Prod.snd hz; simp [bit,he] at hh
    · intro v
      apply Prod.ext
      · simpa [Prod.fst_sum,Prod.smul_fst,smul_eq_mul] using eqsum A ha v
      · simpa [Prod.snd_sum,Prod.smul_snd,smul_eq_mul] using eqsum B hb v
  have finish (A : Finset E) (ha : EvenEdges t h A) (hq : QuotientEven t h A) :
      ∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f := by
    obtain ⟨B,hb,hc⟩ := extend_even t h A hq
    exact cover_flow A B ha hb hc
  rcases hw with ⟨A,ha,hh⟩ | ⟨S,T,hd,hs,ht⟩
  · apply finish A ((even_iff_degree t h A).mpr ha)
    apply (quotient_even_iff_cuts t h A).mpr
    intro U hU
    by_contra! hn
    obtain ⟨e,he,hn'⟩ := hh U (Nat.not_even_iff_odd.mp hn)
    exact hn' (by simp only [hU e he])
  · obtain ⟨A,ha,hcover⟩ := extend_even t h T (quotient_even_of_connects t h T ht)
    have hsub : S ⊆ A := fun e he => (hcover e).resolve_left (Finset.disjoint_left.mp hd he)
    apply finish A ha
    apply quotient_even_of_connects t h A
    intro u v
    apply Relation.ReflTransGen.mono _ u v (hs u v)
    rintro x y ⟨e,he,hexy⟩
    exact ⟨e,hsub he,hexy⟩

set_option maxRecDepth 4096 in
/-- Up to three nonzero boundary colors summing to zero match after one of six linear recolorings. -/
private lemma align {E : Type} (S : Finset E) (c d : E → (ZMod 2 × ZMod 2)) (hn : S.card ≤ 3)
    (hcn : ∀ e, c e ≠ 0) (hdn : ∀ e, d e ≠ 0) (hc : ∑ e ∈ S, c e = 0)
    (hd : ∑ e ∈ S, d e = 0) :
    ∃ F : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2), (∀ a, a ≠ 0 → F a ≠ 0) ∧ ∀ e ∈ S, F (d e) = c e := by
  let recolor (i : Fin 6) (x : (ZMod 2 × ZMod 2)) : (ZMod 2 × ZMod 2) :=
    match i with
    | 0 => x
    | 1 => (x.2,x.1)
    | 2 => (x.1 + x.2,x.2)
    | 3 => (x.1,x.1 + x.2)
    | 4 => (x.2,x.1 + x.2)
    | 5 => (x.1 + x.2,x.1)
  let recoloring (i : Fin 6) : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) := {
    toFun := recolor i
    map_add' := (by dsimp only [recolor]; decide : ∀ (i : Fin 6) (x y : (ZMod 2 × ZMod 2)), recolor i (x+y) = recolor i x + recolor i y) i
    map_smul' := by
      intro a x
      exact (by dsimp only [recolor]; decide : ∀ (i : Fin 6) (a : ZMod 2) (x : (ZMod 2 × ZMod 2)), recolor i (a • x) = a • recolor i x) i a x }
  have recolor_nz (i : Fin 6) (x : (ZMod 2 × ZMod 2)) (hx : x ≠ 0) : recoloring i x ≠ 0 :=
    (by dsimp only [recolor]; decide : ∀ (j : Fin 6) (a : (ZMod 2 × ZMod 2)), a ≠ 0 → recolor j a ≠ 0) i x hx
  have match_one (a b : (ZMod 2 × ZMod 2)) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∃ i : Fin 6, recoloring i a = b :=
    (by dsimp only [recolor]; decide : ∀ a b : (ZMod 2 × ZMod 2), a ≠ 0 → b ≠ 0 → ∃ i : Fin 6, recolor i a = b) a b ha hb
  have match_two (a b x y : (ZMod 2 × ZMod 2)) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
      (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
      ∃ i : Fin 6, recoloring i a = x ∧ recoloring i b = y  := by
    have h : ∀ s : ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) × ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)),
        (s.1.1 ≠ 0 ∧ s.1.2 ≠ 0 ∧ s.1.1 ≠ s.1.2 ∧ s.2.1 ≠ 0 ∧ s.2.2 ≠ 0 ∧ s.2.1 ≠ s.2.2) →
          ∃ i : Fin 6, recolor i s.1.1 = s.2.1 ∧ recolor i s.1.2 = s.2.2 := by dsimp only [recolor]; decide
    exact h ((a,b),(x,y)) ⟨ha,hb,hab,hx,hy,hxy⟩
  have double_color (a : (ZMod 2 × ZMod 2)) : a + a = 0 := (by decide : ∀ x : (ZMod 2 × ZMod 2), x+x=0) a
  have match_boundary (S : Finset E) (c d : E → (ZMod 2 × ZMod 2)) (hn : S.card ≤ 3)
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
      have distinct (f : E → (ZMod 2 × ZMod 2)) (hf : ∀ e, f e ≠ 0) (hs : f a + (f b + f z) = 0) :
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
  obtain ⟨i,hi⟩ := match_boundary S c d hn hcn hdn hc hd
  exact ⟨recoloring i,recolor_nz i,hi⟩

/-- Recolor one local solution, then glue the two solutions on the cut. -/
private lemma glue_sides {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V)
    (U : Finset V) (hs : (univ.filter (fun e => decide (h e ∈ U) ≠ decide (t e ∈ U))).card ≤ 3)
    (left : ∃ c : E → (ZMod 2 × ZMod 2), (∀ e, c e ≠ 0) ∧ ∀ v ∈ U, ∑ e, ((if h e = v then (1 : ZMod 2) else 0) - (if t e = v then 1 else 0)) • c e = 0)
    (right : ∃ c : E → (ZMod 2 × ZMod 2), (∀ e, c e ≠ 0) ∧ ∀ v ∉ U, ∑ e, ((if h e = v then (1 : ZMod 2) else 0) - (if t e = v then 1 else 0)) • c e = 0) :
    ∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f := by
  classical
  let column (u w x : V) : ZMod 2 := (if w = x then 1 else 0) - (if u = x then 1 else 0)
  let law (tail head : E → V) (c : E → (ZMod 2 × ZMod 2)) (v : V) : (ZMod 2 × ZMod 2) :=
    ∑ e, column (tail e) (head e) v • c e
  let crossingEdges (tail head : E → V) (U : Finset V) : Finset E :=
    univ.filter (fun e => decide (head e ∈ U) ≠ decide (tail e ∈ U))
  have sum_column (U : Finset V) (u v : V) :
      (∑ x ∈ U, column u v x) = if decide (v ∈ U) ≠ decide (u ∈ U) then 1 else 0 := by
    have hh (y : V) : (∑ x ∈ U, if y = x then (1 : ZMod 2) else 0) = if y ∈ U then 1 else 0 := by simp
    simp only [column, sum_sub_distrib, hh]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu,hv]
  have shore_sum (tail head : E → V) (U : Finset V) (c : E → (ZMod 2 × ZMod 2)) :
      (∑ v ∈ U, law tail head c v) = ∑ e ∈ crossingEdges tail head U, c e := by
    classical
    simp only [law]
    dsimp only [crossingEdges]
    rw [sum_comm, sum_filter]
    apply sum_congr rfl
    intro e _
    rw [← sum_smul, sum_column]
    split <;> simp
  have same_law (tail head : E → V) (v : V) (c d : E → (ZMod 2 × ZMod 2))
      (h : ∀ e, (tail e = v ∨ head e = v) → c e = d e) :
      law tail head c v = law tail head d v := by
    classical
    apply sum_congr rfl
    intro e _
    by_cases ht : tail e = v
    · rw [h e (Or.inl ht)]
    by_cases hh : head e = v
    · rw [h e (Or.inr hh)]
    simp [column, ht, hh]
  obtain ⟨c,hcn,hc⟩ := left
  obtain ⟨d,hdn,hd⟩ := right
  let S := crossingEdges t h U
  have hcs : ∑ e ∈ S, c e = 0 :=
    (shore_sum t h U c).symm.trans (sum_eq_zero fun v hv => hc v hv)
  have hcomp : crossingEdges t h Uᶜ = S := by
    ext e
    by_cases hh : h e ∈ U <;> by_cases ht : t e ∈ U <;> simp [S,crossingEdges,hh,ht]
  have hds : ∑ e ∈ S, d e = 0 := by
    rw [← hcomp, ← shore_sum]
    exact sum_eq_zero (fun v hv => hd v (Finset.mem_compl.mp hv))
  obtain ⟨F,Fn,hm⟩ := align S c d hs hcn hdn hcs hds
  let a (e : E) := F (d e)
  let f (e : E) := if t e ∈ U then c e else a e
  have hda (v : V) (hv : v ∉ U) : law t h a v = 0 := by
    have hz := congrArg F (hd v hv)
    simpa only [law,column,map_sum,map_smul,map_zero,a] using hz
  apply (binary_integers t h).mpr
  refine ⟨f,?_,?_⟩
  · intro e
    by_cases ht : t e ∈ U
    · simpa [f,ht] using hcn e
    · simpa [f,ht,a] using Fn (d e) (hdn e)
  · intro v
    change law t h f v = 0
    by_cases hv : v ∈ U
    · apply (same_law t h v f c ?_).trans (hc v hv)
      intro e he
      by_cases ht : t e ∈ U
      · simp [f,ht]
      · have hh : h e ∈ U := by rcases he with he | he <;> simp_all
        exact (show f e = a e by simp [f,ht]).trans (hm e (by simp [S,crossingEdges,hh,ht]))
    · apply (same_law t h v f a ?_).trans (hda v hv)
      intro e he
      by_cases ht : t e ∈ U
      · have hh : h e ∉ U := by rcases he with he | he <;> simp_all
        exact (show f e = c e by simp [f,ht]).trans (hm e (by simp [S,crossingEdges,hh,ht])).symm
      · simp [f,ht]

private lemma glue_contractions {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V)
    (U : Finset V) (hs : (univ.filter (fun e => decide (h e ∈ U) ≠ decide (t e ∈ U))).card ≤ 3) :
    let L (v : V) : Option {x : V // x ∈ U} := if hv : v ∈ U then some ⟨v,hv⟩ else none
    let R (v : V) : Option {x : V // x ∈ Uᶜ} := if hv : v ∈ Uᶜ then some ⟨v,hv⟩ else none
    (∃ f : E → ℤ, IsNowhereZeroFlow (L ∘ t) (L ∘ h) 4 f) →
    (∃ f : E → ℤ, IsNowhereZeroFlow (R ∘ t) (R ∘ h) 4 f) →
    ∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f := by
  classical
  intro L R hL hR
  have shore (S : Finset V) (π : V → Option {x : V // x ∈ S})
      (hp : ∀ x w, π x = some w ↔ x = w.val)
      (hf : ∃ f : E → ℤ, IsNowhereZeroFlow (π ∘ t) (π ∘ h) 4 f) :
      ∃ c : E → (ZMod 2 × ZMod 2), (∀ e, c e ≠ 0) ∧ ∀ v ∈ S, ∑ e, ((if h e = v then (1 : ZMod 2) else 0) - (if t e = v then 1 else 0)) • c e = 0 := by
    obtain ⟨c,hn,hc⟩ := (binary_integers (π ∘ t) (π ∘ h)).mp hf
    exact ⟨c,hn,fun v hv => by simpa only [Function.comp_apply,hp] using hc (some ⟨v,hv⟩)⟩
  have keep (S : Finset V) (x : V) (w : {v : V // v ∈ S}) :
      (if hv : x ∈ S then some (⟨x,hv⟩ : {v : V // v ∈ S}) else none) = some w ↔ x = w.val := by
    by_cases hx : x ∈ S <;> simp [hx,Subtype.ext_iff]
    exact fun he => hx (he ▸ w.property)
  apply glue_sides t h U hs
  · exact shore U L (keep U) hL
  · obtain ⟨c,hn,hc⟩ := shore Uᶜ R (keep Uᶜ) hR
    exact ⟨c,hn,fun v hv => hc v (mem_compl.mpr hv)⟩

private lemma cubic_binary {V E : Type} [DecidableEq V] [Fintype E] (t h : E → V)
    (hloop : ∀ e, t e ≠ h e) (hcard : ∀ v, (univ.filter (fun e => t e = v ∨ h e = v)).card = 3)
    (hcolor : ∃ g : E → Fin 3, ∀ v, Set.InjOn g ((univ.filter (fun e => t e = v ∨ h e = v) : Finset E) : Set E)) :
    ∃ c : E → ZMod 2 × ZMod 2, (∀ e, c e ≠ 0) ∧
      ∀ v, ∑ e, ((if h e = v then (1 : ZMod 2) else 0) - (if t e = v then 1 else 0)) • c e = 0 := by
  classical
  obtain ⟨g,hg⟩ := hcolor
  let eqv : Fin 3 ≃ {c : ZMod 2 × ZMod 2 // c ≠ 0} :=
    Fintype.equivOfCardEq (by decide : Fintype.card (Fin 3) = Fintype.card {c : ZMod 2 × ZMod 2 // c ≠ 0})
  let c (e : E) := (eqv (g e)).val
  have hn (e : E) : c e ≠ 0 := (eqv (g e)).property
  refine ⟨c,hn,?_⟩
  intro v
  let S := univ.filter (fun e => t e = v ∨ h e = v)
  have hs : (∑ e, ((if h e = v then (1 : ZMod 2) else 0) - (if t e = v then 1 else 0)) • c e) = ∑ e ∈ S, c e := by
    rw [show S = univ.filter (fun e => t e = v ∨ h e = v) by rfl, sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases ht : t e = v <;> by_cases hh : h e = v
    · exact False.elim (hloop e (ht.trans hh.symm))
    all_goals simp [ht,hh]
  rw [hs]
  obtain ⟨a,b,z,hab,haz,hbz,hS⟩ := card_eq_three.mp (hcard v)
  change S = {a,b,z} at hS
  have hi (x y : E) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : c x ≠ c y := by
    intro he
    exact hne (hg v hx hy (eqv.injective (Subtype.ext he)))
  have ha : a ∈ S := by rw [hS]; simp
  have hb : b ∈ S := by rw [hS]; simp
  have hz : z ∈ S := by rw [hS]; simp
  have h3 : ∀ s : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
      (s.1 ≠ 0 ∧ s.2.1 ≠ 0 ∧ s.2.2 ≠ 0 ∧ s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2) →
        s.1 + (s.2.1 + s.2.2) = 0 := by decide
  rw [hS, sum_insert (by simp [hab,haz]), sum_insert (by simp [hbz]), sum_singleton]
  exact h3 (c a,c b,c z) ⟨hn _,hn _,hn _,hi _ _ ha hb hab,hi _ _ ha hz haz,hi _ _ hb hz hbz⟩

private lemma even_binary {V E : Type} [DecidableEq V] [Fintype E] (t h : E → V)
    (he : ∀ v, Even ((univ.filter (fun e => h e = v)).card + (univ.filter (fun e => t e = v)).card)) : ∃ c : E → ZMod 2 × ZMod 2, (∀ e, c e ≠ 0) ∧
      ∀ v, ∑ e, ((if h e = v then (1 : ZMod 2) else 0) - (if t e = v then 1 else 0)) • c e = 0 := by
  classical
  let one : ZMod 2 × ZMod 2 := (1,0)
  refine ⟨fun _ => one,fun _ => by change ((1,0) : ZMod 2 × ZMod 2) ≠ 0; decide,?_⟩
  intro v
  rw [← sum_smul]
  suffices hs : (∑ e, ((if h e = v then (1 : ZMod 2) else 0) - (if t e = v then 1 else 0))) = 0 by rw [hs,zero_smul]
  have cnt (j : E → V) : (∑ e, if j e = v then (1 : ZMod 2) else 0) =
      ((univ.filter (fun e => j e = v)).card : ZMod 2) := by rw [← sum_filter]; simp
  rw [sum_sub_distrib,cnt,cnt,CharTwo.sub_eq_add,← Nat.cast_add]
  exact ZMod.natCast_eq_zero_iff_even.mpr (he v)

section Contractions

variable {V E W : Type}

private lemma bridgeless_image (π : V → W) (tail head : E → V) (hb : Bridgeless tail head) :
    Bridgeless (π ∘ tail) (π ∘ head) := by
  intro e
  apply Relation.ReflTransGen.lift π _ _ _ (hb e)
  rintro a b ⟨j,hj,hj'⟩
  refine ⟨j,hj,?_⟩
  rcases hj' with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact Or.inl ⟨congrArg π h1,congrArg π h2⟩
  · exact Or.inr ⟨congrArg π h1,congrArg π h2⟩

/-- A connected vertex set pulls back to a connected set under a contraction
with connected fibers. A quotient walk is lifted one edge at a time. -/
private lemma preimage_connected (π : V → W) (tail head : E → V)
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

private lemma minor_pullback {P : Type} (π : V → W) (tail head : E → V) (H : SimpleGraph P)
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

end Contractions

private lemma free_after_collapse {V E P : Type} [Fintype V] [DecidableEq V] (t h : E → V)
    (U : Finset V) (π : V → Option {x : V // x ∈ U})
    (hn : ∀ x, π x = none ↔ x ∉ U) (hs : ∀ x w, π x = some w ↔ x = w.val)
    (H : SimpleGraph P) (hnonempty : (Uᶜ : Finset V).Nonempty)
    (hconn : InducesConnected t h (U : Set V)ᶜ) (hf : ¬ HasMinor t h H) :
    ¬ HasMinor (π ∘ t) (π ∘ h) H := by
  apply mt (minor_pullback π t h H ?_ ?_) hf
  · intro w
    cases w with
    | none =>
      obtain ⟨x,hx⟩ := hnonempty
      exact ⟨x,(hn x).mpr (mem_compl.mp hx)⟩
    | some w => exact ⟨w.val,(hs _ _).mpr rfl⟩
  · intro w
    cases w with
    | none =>
      have he : {v : V | π v = none} = (U : Set V)ᶜ := by ext x; exact hn x
      rwa [he]
    | some w =>
      intro a ha b hb
      rw [(hs a w).mp ha,(hs b w).mp hb]

/-- Loopless cubic graphs in the remaining class admit proper three-edge-colorings. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
    Bridgeless t h → ¬ HasMinor t h petersen →
    (∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card →
        InducesConnected t h (U : Set V) → InducesConnected t h (U : Set V)ᶜ →
          4 ≤ (univ.filter (fun e => decide (h e ∈ U) ≠ decide (t e ∈ U))).card) →
    ((∀ e, t e ≠ h e) ∧ ∀ v, (univ.filter (fun e => t e = v ∨ h e = v)).card = 3) →
    ∃ g : E → Fin 3, ∀ v, Set.InjOn g ((univ.filter (fun e => t e = v ∨ h e = v) : Finset E) : Set E)

/-- In a remaining noncubic graph of mixed or odd degrees with no pair of
edge-disjoint connected spanning subgraphs, some even edge set meets every odd cut. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
    Bridgeless t h → ¬ HasMinor t h petersen →
    (∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card →
        InducesConnected t h (U : Set V) → InducesConnected t h (U : Set V)ᶜ →
          4 ≤ (univ.filter (fun e => decide (h e ∈ U) ≠ decide (t e ∈ U))).card) →
    ¬ ((∀ e, t e ≠ h e) ∧ ∀ v, (univ.filter (fun e => t e = v ∨ h e = v)).card = 3) →
    (∃ v, Odd ((univ.filter (fun e => h e = v)).card + (univ.filter (fun e => t e = v)).card)) →
    ¬ (∃ S T : Finset E, Disjoint S T ∧ (∀ u v : V, Relation.ReflTransGen
          (fun x y => ∃ e ∈ S, (t e = x ∧ h e = y) ∨ (t e = y ∧ h e = x)) u v) ∧ (∀ u v : V, Relation.ReflTransGen
          (fun x y => ∃ e ∈ T, (t e = x ∧ h e = y) ∨ (t e = y ∧ h e = x)) u v)) →
    ∃ A : Finset E,
      (∀ v, Even ((A.filter (fun e => h e = v)).card + (A.filter (fun e => t e = v)).card)) ∧
      ∀ U : Finset V, Odd ((univ.filter (fun e => decide (h e ∈ U) ≠ decide (t e ∈ U))).card) →
        ∃ e ∈ A, decide (h e ∈ U) ≠ decide (t e ∈ U)

theorem main : H1 → H2 → OMA.R_opg_4_flow_conjecture_R1.H2 := by
  classical
  intro h1 h2
  have claim (n : ℕ) : ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V),
      Fintype.card V = n → Bridgeless t h → ¬ HasMinor t h petersen →
        ∃ f : E → ℤ, IsNowhereZeroFlow t h 4 f := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ _ t h hsize hb hf
      by_cases hcore : (∀ U : Finset V, 2 ≤ U.card → 2 ≤ Uᶜ.card →
        InducesConnected t h (U : Set V) → InducesConnected t h (U : Set V)ᶜ →
          4 ≤ (univ.filter (fun e => decide (h e ∈ U) ≠ decide (t e ∈ U))).card)
      · by_cases hreg : (∀ e, t e ≠ h e) ∧ ∀ v, (univ.filter (fun e => t e = v ∨ h e = v)).card = 3
        · exact (binary_integers t h).mpr (cubic_binary t h hreg.1 hreg.2 (h1 V E t h hb hf hcore hreg))
        by_cases htrees : ∃ S T : Finset E, Disjoint S T ∧ (∀ u v : V, Relation.ReflTransGen
          (fun x y => ∃ e ∈ S, (t e = x ∧ h e = y) ∨ (t e = y ∧ h e = x)) u v) ∧ (∀ u v : V, Relation.ReflTransGen
          (fun x y => ∃ e ∈ T, (t e = x ∧ h e = y) ∨ (t e = y ∧ h e = x)) u v)
        · exact flow_from_structural_witness t h (Or.inr htrees)
        by_cases hall : ∀ v, Even ((univ.filter (fun e => h e = v)).card + (univ.filter (fun e => t e = v)).card)
        · exact (binary_integers t h).mpr (even_binary t h hall)
        · push Not at hall
          obtain ⟨v,hv⟩ := hall
          exact flow_from_structural_witness t h (Or.inl
            (h2 V E t h hb hf hcore hreg ⟨v,Nat.not_even_iff_odd.mp hv⟩ htrees))
      · push Not at hcore
        obtain ⟨U,hu,hv,hl,hr,hcut⟩ := hcore
        have one (S : Finset V) (hS : 2 ≤ Sᶜ.card) (hconn : InducesConnected t h (S : Set V)ᶜ) :
            let π (v : V) : Option {x : V // x ∈ S} := if hv : v ∈ S then some ⟨v,hv⟩ else none
            ∃ f : E → ℤ, IsNowhereZeroFlow (π ∘ t) (π ∘ h) 4 f := by
          let W := Option {v : V // v ∈ S}
          let π (v : V) : W := if hv : v ∈ S then some ⟨v,hv⟩ else none
          change ∃ f : E → ℤ, IsNowhereZeroFlow (π ∘ t) (π ∘ h) 4 f
          have hlt : Fintype.card W < n := by
            have hadd := card_add_card_compl S
            rw [show Fintype.card W = S.card + 1 by simp [W,Fintype.card_option]]
            omega
          apply ih _ hlt W E (π ∘ t) (π ∘ h) rfl
          · exact bridgeless_image π t h hb
          · apply free_after_collapse t h S π ?_ ?_ petersen (card_pos.mp (by omega)) hconn hf
            · intro x; by_cases hx : x ∈ S <;> simp [π,hx]
            · intro x w
              by_cases hx : x ∈ S <;> simp [π,hx,Subtype.ext_iff]
              exact fun he => hx (he ▸ w.property)
        exact glue_contractions t h U (by omega) (one U hv hr) (one Uᶜ (by simpa using hu) (by simpa using hl))
  intro V E _ _ _ t h _ hb hf
  exact claim (Fintype.card V) V E t h rfl hb hf

end OMA.R_opg_4_flow_conjecture_R1_H2_R2
