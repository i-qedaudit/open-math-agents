import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1
import Mathlib

-- Credit: @i-qedaudit

/-!
It suffices to bound the limiting minimum-outdegree density of large
out-regular digraphs that have a spanning family of disjoint directed
cycles of length K+1. H1 is the triangle case. H2 concerns larger girths.
Neither hypothesis has a prescribed error rate or threshold.

Replace each vertex by b copies at each of K+1 cyclically ordered levels.
Within a fiber put all arcs to the next level; for each old arc put all
arcs between the two fibers. A cycle of length at most K cannot stay in
one fiber. Deleting its stationary projected steps gives a short cycle
in the old graph. The construction raises the density strictly past
1/K from any putative exact counterexample, by an amount independent
of b. It therefore contradicts the indicated eventual bounds.

The short closed-walk extraction and the digon bound used below are
the lemmas in the two already merged parent reductions.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R2
open Finset OMA.S_opg_caccetta_haggkvist_conjecture
open OMA.R_opg_caccetta_haggkvist_conjecture_R1

/-- Delete stationary steps without losing the endpoints of a projected walk. -/
theorem compress {V : Type} (G : Digraph V) (f : ℕ → V) (n : ℕ)
    (moves : ∀ i < n, f i=f (i+1) ∨ G.Adj (f i) (f (i+1))) :
    ∃ m≤n, ∃ p : ℕ → V, p 0=f 0 ∧ p m=f n ∧
      (∀ i < m, G.Adj (p i) (p (i+1))) ∧ (m=0 → ∀ i≤n, f i=f 0) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun _ => f 0,rfl,rfl,by omega,by simp⟩
  | succ n ih =>
    obtain ⟨m,le,p,h0,hn,path,still⟩ := ih (fun i hi => moves i (by omega))
    rcases moves n (by omega) with st|e
    · refine ⟨m,by omega,p,h0,hn.trans st,path,?_⟩
      intro hm i hi
      by_cases h : i≤n
      · exact still hm i h
      · obtain rfl : i=n+1 := by omega
        exact st.symm.trans (still hm n le_rfl)
    · let q (i : ℕ) := if i ≤ m then p i else f (n+1)
      refine ⟨m+1,by omega,q,by simpa [q] using h0,by simp [q],?_,by omega⟩
      intro i hi
      by_cases h : i=m
      · subst i
        simpa [q,hn] using e
      · have lt : i < m := by omega
        simpa [q,lt.le,show i+1 ≤ m by omega] using path i lt

theorem unpack_cycle {W : Type} {D : Digraph W} {k : ℕ} (hc : HasDirectedCycleOfLength D k) :
    2≤k ∧ ∃ w : ℕ → W, w k=w 0 ∧ ∀ i < k, D.Adj (w i) (w (i+1)) := by
  obtain ⟨hk,c,_,edge⟩ := hc
  let w (i : ℕ) := c ⟨i%k,Nat.mod_lt _ (by omega)⟩
  refine ⟨hk,w,by simp [w],?_⟩
  intro i hi
  let u : Fin k := ⟨i,hi⟩
  haveI : NeZero k := ⟨by omega⟩
  have e : finRotate k u=⟨(i+1)%k,Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1<k by omega)]
  have eu : w i=c u := by simp [w,u,Nat.mod_eq_of_lt hi]
  rw [eu]
  have o := edge u
  rw [e] at o
  exact o

theorem product_no_short {V : Type} (G : Digraph V) (loop : ∀ x, ¬ G.Adj x x)
    (K b : ℕ) (no : ¬∃ k, k≤K ∧ HasDirectedCycleOfLength G k)
    (D : Digraph ((V × Fin b) × ZMod (K+1)))
    (adj : ∀ x y, D.Adj x y ↔
      G.Adj x.1.1 y.1.1 ∨ (x.1.1=y.1.1 ∧ y.2=x.2+1)) :
    ¬∃ k, k≤K ∧ HasDirectedCycleOfLength D k := by
  rintro ⟨k,hk,hc⟩
  obtain ⟨two,w,closed,edge⟩ := unpack_cycle hc
  let f (i : ℕ) := (w i).1.1
  have moves (i : ℕ) (hi : i<k) : f i=f (i+1) ∨ G.Adj (f i) (f (i+1)) := by
    exact ((adj _ _).mp (edge i hi)).elim Or.inr (fun h => Or.inl h.1)
  obtain ⟨m,le,p,h0,hn,path,still⟩ := compress G f k moves
  by_cases hz : m=0
  · have phase (i) (hi : i≤k) : (w i).2=(w 0).2 + i := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hl : i<k := by omega
        have he : (w (i+1)).2=(w i).2+1 := by
          rcases (adj _ _).mp (edge i hl) with o|s
          · change G.Adj (f i) (f (i+1)) at o
            rw [still hz i hl.le, still hz (i+1) hi] at o
            exact (loop _ o).elim
          · exact s.2
        rw [he,ih hl.le,Nat.cast_succ]
        abel
    have ph := phase k le_rfl
    rw [closed] at ph
    have zero : (k:ZMod (K+1))=0 := by simpa using ph.symm
    have dvd := (ZMod.natCast_eq_zero_iff k (K+1)).mp zero
    have := Nat.le_of_dvd (by omega : 0<k) dvd
    omega
  · obtain ⟨j,hj,c⟩ := cycle_of_closed_walk G loop m p (by omega)
      (hn.trans ((congrArg (fun v => v.1.1) closed).trans h0.symm)) path
    exact no ⟨j,hj.trans (le.trans hk),c⟩

theorem product_degree {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (loop : ∀ x, ¬G.Adj x x) (r : ℕ) (deg : ∀ x, outdegree G x=r) (K b : ℕ)
    (D : Digraph ((V × Fin b) × ZMod (K+1))) [DecidableRel D.Adj]
    (adj : ∀ x y, D.Adj x y ↔ G.Adj x.1.1 y.1.1 ∨ (x.1.1=y.1.1 ∧ y.2=x.2+1))
    (x : (V × Fin b) × ZMod (K+1)) : outdegree D x=b*((K+1)*r+1) := by
  classical
  let A := (((univ.filter (G.Adj x.1.1)) ×ˢ (univ : Finset (Fin b))) ×ˢ
    (univ : Finset (ZMod (K+1))))
  let B := (({x.1.1} ×ˢ (univ : Finset (Fin b))) ×ˢ {x.2+1})
  have eq : univ.filter (D.Adj x)=A∪B := by
    ext y
    simp only [A,B,mem_union,mem_product,mem_filter,mem_univ,mem_singleton,true_and,and_true,adj]
    tauto
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro y ha hb
    have e : G.Adj x.1.1 y.1.1 := by simpa [A] using ha
    have h : y.1.1=x.1.1 ∧ y.2=x.2+1 := by simpa only [B,mem_product,mem_singleton,mem_univ,and_true] using hb
    exact loop _ (h.1 ▸ e)
  change (univ.filter (D.Adj x)).card=_
  rw [eq,card_union_of_disjoint disj]
  have d' : (univ.filter (G.Adj x.1.1)).card=r := deg _
  simp [A,B,d',ZMod.card]
  ring

/-- Asymptotic triangle threshold for graphs with a directed four-cycle factor. -/
def H1 : Prop :=
  ∀ t : ℕ, 0 < t → ∃ N : ℕ, ∀ (B : Type) [Fintype B] [Nonempty B]
      (D : Digraph (B × ZMod (3+1))) [DecidableRel D.Adj] (s : ℕ),
      N ≤ Fintype.card (B × ZMod (3+1)) → (∀ x, ¬D.Adj x x) →
      (∀ x, outdegree D x=s) → (∀ x j, D.Adj (x,j) (x,j+1)) →
      (¬∃ k, k ≤ 3 ∧ HasDirectedCycleOfLength D k) →
      t*3*s ≤ (t+1)*Fintype.card (B × ZMod (3+1))

/-- Asymptotic thresholds for larger girths with the specified cycle factor. -/
def H2 : Prop :=
  ∀ K : ℕ, 4 ≤ K → ∀ t : ℕ, 0 < t → ∃ N : ℕ, ∀ (B : Type) [Fintype B] [Nonempty B]
      (D : Digraph (B × ZMod (K+1))) [DecidableRel D.Adj] (s : ℕ),
      N ≤ Fintype.card (B × ZMod (K+1)) → (∀ x, ¬D.Adj x x) →
      (∀ x, outdegree D x=s) → (∀ x j, D.Adj (x,j) (x,j+1)) →
      (¬∃ k, k ≤ K ∧ HasDirectedCycleOfLength D k) →
      t*K*s ≤ (t+1)*Fintype.card (B × ZMod (K+1))

/-- Asymptotic degree control on the displayed cycle factors implies the exact rounded bound. -/
theorem amplify {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r K : ℕ) (hK : 1 ≤ K) (loop : ∀ x, ¬G.Adj x x) (deg : ∀ x, outdegree G x=r)
    (hn : Fintype.card V ≤ K*r)
    (lim : ∀ t : ℕ, 0<t → ∃ N : ℕ, ∀ (B : Type) [Fintype B] [Nonempty B]
      (D : Digraph (B × ZMod (K+1))) [DecidableRel D.Adj] (s : ℕ),
      N ≤ Fintype.card (B × ZMod (K+1)) → (∀ x, ¬D.Adj x x) →
      (∀ x, outdegree D x=s) → (∀ x j, D.Adj (x,j) (x,j+1)) →
      (¬∃ k, k ≤ K ∧ HasDirectedCycleOfLength D k) →
      t*K*s ≤ (t+1)*Fintype.card (B × ZMod (K+1))) :
    ∃ k, k ≤ K ∧ HasDirectedCycleOfLength G k := by
  classical
  by_contra no
  let X := (K+1)*Fintype.card V
  let Y := (K+1)*r+1
  let t := X+1
  obtain ⟨N,estimate⟩ := lim t (by dsimp [t]; omega)
  let b := N+1
  let D : Digraph ((V × Fin b) × ZMod (K+1)) :=
    ⟨fun x y => G.Adj x.1.1 y.1.1 ∨ (x.1.1=y.1.1 ∧ y.2=x.2+1)⟩
  have adj (x y) : D.Adj x y ↔
      G.Adj x.1.1 y.1.1 ∨ (x.1.1=y.1.1 ∧ y.2=x.2+1) := Iff.rfl
  have order : Fintype.card ((V × Fin b) × ZMod (K+1))=b*X := by
    simp [X,Fintype.card_prod,ZMod.card]
    ring
  have bx : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (Fintype.card_ne_zero))
  have large : N≤Fintype.card ((V × Fin b) × ZMod (K+1)) := by
    rw [order]
    have h := Nat.mul_le_mul_left b bx
    dsimp [b] at *
    simpa using (show N≤(N+1)*X by omega)
  have loopD (x) : ¬D.Adj x x := by
    rintro (e|⟨_,p⟩)
    · exact loop _ e
    · have z : (1:ZMod (K+1))=0 := by simpa using p.symm
      have dv := (ZMod.one_eq_zero_iff).mp z
      omega
  have inequality := estimate (V × Fin b) D (b*Y) large loopD
    (product_degree G loop r deg K b D adj) (fun _ _ => Or.inr ⟨rfl,rfl⟩)
    (product_no_short G loop K b no D adj)
  rw [order] at inequality
  have cancelled : t*(K*Y) ≤ (t+1)*X := by
    have scaled : b*(t*(K*Y)) ≤ b*((t+1)*X) := by
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using inequality
    exact Nat.le_of_mul_le_mul_left scaled (by dsimp [b]; omega)
  have gap : X + 1 ≤ K * Y := by
    calc
      X+1 ≤ (K+1)*(K*r)+K := Nat.add_le_add (Nat.mul_le_mul_left _ hn) hK
      _ = K*Y := by dsimp [Y]; ring
  have h := (Nat.mul_le_mul_left t gap).trans cancelled
  dsimp [t] at h
  nlinarith

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1.H2 := by
  classical
  intro first later V _ _ G _ r hr loop deg _ _ no3 _ _
  let K := ⌈(Fintype.card V : ℚ)/r⌉₊
  have pos : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have above : 2*r<Fintype.card V := by
    by_contra! h
    have c := OMA.CHReciprocity.digon_of_double_degree G loop r (fun x => (deg x).ge) h
    exact no3 ⟨2,by decide,c⟩
  have three : 3 ≤ K := by
    apply Nat.lt_ceil.mpr
    exact (lt_div_iff₀ pos).mpr (by exact_mod_cast above)
  have hn : Fintype.card V ≤ K*r := by
    exact_mod_cast (div_le_iff₀ pos).mp (Nat.le_ceil ((Fintype.card V : ℚ)/r))
  apply amplify G r K (by omega) loop deg hn
  by_cases h : K=3
  · rw [h]
    exact first
  · exact later K (by omega)

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R2
