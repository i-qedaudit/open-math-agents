import NinePairs

/-! Compress a sorted digit word into its distinct nested pairs of end digits. -/
namespace NestedKaprekarBands
open KaprekarDigits NinePairs

abbrev Edge := ℤ × ℤ

def edge (r : Band) : Edge := (r.low, r.high)
def edges (rs : List Band) := rs.map edge
def midpoint (m : ℤ) (z : ℕ) : Option ℤ := if z=0 then none else some m

def inside (l h : ℤ) (m : Option ℤ) : List Edge → Prop
  | [] => ∀ c, m=some c → l≤c ∧ c≤h
  | e::_ => l≤e.1 ∧ e.2≤h

def distinctNext (e : Edge) : List Edge → Prop
  | [] => True
  | f::_ => e≠f

def chain (m : Option ℤ) : List Edge → Prop
  | [] => True
  | e::es => e.1<e.2 ∧ inside e.1 e.2 m es ∧ distinctNext e es ∧ chain m es

def copiesPositive (rs : List Band) := ∀ r ∈ rs, 0 < r.copies

private def addEnds (l h : ℤ) : List Band → List Band
  | [] => [⟨l,h,1⟩]
  | r::rs => if l=r.low ∧ h=r.high then ⟨l,h,r.copies+1⟩::rs else ⟨l,h,1⟩::r::rs

private theorem add_source (l h m : ℤ) (z : ℕ) (rs : List Band) :
    source m z (addEnds l h rs)=l::(source m z rs++[h]) := by
  cases rs with
  | nil => simp [addEnds,source]
  | cons r rs =>
    by_cases same : l=r.low ∧ h=r.high
    · obtain ⟨rfl,rfl⟩ := same
      simp only [addEnds, and_self, ↓reduceIte,source,
        List.replicate_succ (a:=r.low), List.replicate_succ' (a:=r.high),
        List.cons_append,List.append_assoc]
    · simp [addEnds,same,source]

private theorem add_gaps (l h : ℤ) (rs : List Band) :
    gaps (addEnds l h rs)=(h-l)::gaps rs := by
  cases rs with
  | nil => simp [addEnds,gaps]
  | cons r rs =>
    by_cases same : l=r.low ∧ h=r.high
    · obtain ⟨rfl,rfl⟩ := same
      simp [addEnds,gaps,List.replicate_succ]
    · simp [addEnds,same,gaps]

private theorem add_well {l h : ℤ} {m : Option ℤ} {rs : List Band}
    (p : copiesPositive rs) (ch : chain m (edges rs)) (inner : inside l h m (edges rs)) (lt : l<h) :
    copiesPositive (addEnds l h rs) ∧ chain m (edges (addEnds l h rs)) ∧
    ∀ L H : ℤ, L≤l → h≤H → inside L H m (edges (addEnds l h rs)) := by
  cases rs with
  | nil =>
    simp only [addEnds, edges,List.map_cons,List.map_nil,edge,chain,distinctNext,and_true,inside] at *
    refine ⟨?_,⟨lt,inner⟩,fun L H a b => ⟨a,b⟩⟩
    simp [copiesPositive]
  | cons r rs =>
    by_cases same : l=r.low ∧ h=r.high
    · obtain ⟨rfl,rfl⟩ := same
      simp only [addEnds,and_self,↓reduceIte,edges,List.map_cons,edge] at *
      refine ⟨?_,ch,fun L H a b => ⟨a,b⟩⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact Nat.zero_lt_succ _
      · exact p v (List.mem_cons_of_mem _ hv)
    · simp only [addEnds,same,↓reduceIte,edges,List.map_cons,edge]
      refine ⟨?_,⟨lt,inner,?_,ch⟩,fun L H a b => ⟨a,b⟩⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact Nat.zero_lt_succ 0
        · exact p v hv
      · change (l,h) ≠ (r.low,r.high)
        simpa only [ne_eq,Prod.mk.injEq] using same

/-- Consecutive copies of an unchanged pair form one positive run. The remaining
    distinct pairs form a strictly nested chain, regardless of digit width. -/
theorem compress {w p : List ℤ} {z : ℕ} (peel : Peel w p z) (ord : w.Pairwise (·≤·))
    {L H : ℤ} (bounds : ∀ d∈w, L≤d ∧ d≤H) :
    ∃ (rs : List Band) (m : ℤ), source m z rs=w ∧ gaps rs=p ∧ copiesPositive rs ∧
      chain (midpoint m z) (edges rs) ∧ inside L H (midpoint m z) (edges rs) := by
  induction peel generalizing L H with
  | flat a n =>
    refine ⟨[],a,rfl,rfl,by simp [copiesPositive],trivial,?_⟩
    intro c hc
    by_cases empty : n=0
    · simp [midpoint,empty] at hc
    · have eq : a=c := by simpa [midpoint,empty] using hc
      subst c
      exact bounds a (by simp [empty])
  | @wrap w p z a b lt hp ih =>
    obtain ⟨left,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨wo,_,right⟩ := List.pairwise_append.mp tail
    have inner : ∀ d∈w, a≤d ∧ d≤b := fun d hd =>
      ⟨left d (by simp [hd]), right d hd b (by simp)⟩
    obtain ⟨rs,m,src,gap,pos,ch,inside'⟩ := ih wo inner
    obtain ⟨pp,cc,bb⟩ := add_well pos ch inside' lt
    exact ⟨addEnds a b rs,m,by rw [add_source,src],by rw [add_gaps,gap],pp,cc,
      bb L H (bounds a (by simp)).1 (bounds b (by simp)).2⟩

end NestedKaprekarBands
