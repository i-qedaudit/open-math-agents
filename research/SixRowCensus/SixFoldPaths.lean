import SixFoldState
import SixFoldArcs

/-! Arithmetic path recognition and the absence of duplicate drawings. -/
namespace SixFoldPaths
open SixFoldColumns SixFoldState SixFoldArcs SixFoldTable SixFoldCensus

def score (s : ℕ) (odd : Bool) (center : ℕ) : List ℕ → ℕ
  | [] => closeClues s odd center
  | m::r => clueGain s m+score (successor s m) odd center r
def pairs (odd : Bool) (center : ℕ) (l : List ℕ) := (l.map ink).sum+closeInk odd center

def represents (s t : ℕ) (odd : Bool) (p : Trace) :=
  p.left.length=t ∧ scans s p.left ∧ centered (p.left.foldl successor s) odd p.center=true ∧
    p.clues=score s odd p.center p.left ∧ p.pairs=pairs odd p.center p.left

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

theorem recognize (odd : Bool) (t : ℕ) {i : ℕ} (hi : i<234) (p : Trace) :
    p ∈ draws odd t i ↔ represents (code i) t odd p := by
  induction t generalizing i p with
  | zero =>
    constructor
    · intro h
      obtain ⟨⟨m,g,b⟩,mem,rfl⟩ := List.mem_map.1 h
      obtain ⟨ok,rfl,rfl⟩ := (close_iff hi).mp mem
      exact ⟨rfl,trivial,ok,rfl,by simp [pairs]⟩
    · obtain ⟨l,m,g,b⟩ := p
      rintro ⟨len,_,ok,eq,ib⟩
      change l.length=0 at len
      obtain rfl := List.length_eq_zero_iff.mp len
      change g=closeClues (code i) odd m at eq
      change b=pairs odd m [] at ib
      exact List.mem_map.2 ⟨(m,g,b),(close_iff hi).mpr ⟨ok,eq,by simpa [pairs] using ib⟩,rfl⟩
  | succ t ih =>
    constructor
    · intro h
      obtain ⟨⟨m,d,g,b⟩,edge,mem⟩ := List.mem_flatMap.1 h
      obtain ⟨q,qmem,rfl⟩ := List.mem_map.1 mem
      have step := (possible_iff hi).mpr ⟨d,g,b,edge⟩
      obtain ⟨hd,dest,rfl,rfl⟩ := (table _ hi).2.1 m d g b edge
      obtain ⟨len,pass,mid,val,black⟩ := (ih hd q).mp qmem
      rw [dest] at pass mid val
      exact ⟨by simpa [prepend] using len,⟨step,pass⟩,mid,
        by simp [prepend,score,val],by simp [prepend,pairs,black,Nat.add_assoc]⟩
    · obtain ⟨l,c,G,B⟩ := p
      rintro ⟨len,pass,mid,scoreEq,inkEq⟩
      cases l with
      | nil => cases len
      | cons m l =>
        change possible (code i) m=true ∧ scans (successor (code i) m) l at pass
        obtain ⟨d,g,b,edge⟩ := (possible_iff hi).mp pass.1
        obtain ⟨hd,dest,rfl,rfl⟩ := (table _ hi).2.1 m d g b edge
        let q : Trace := ⟨l,c,score (code d) odd c l,pairs odd c l⟩
        have qmem : q ∈ draws odd t d := (ih hd q).mpr ⟨by simpa using len,by simpa [dest] using pass.2,
          by simpa [dest] using mid,rfl,rfl⟩
        refine List.mem_flatMap.2 ⟨_,edge,List.mem_map.2 ⟨q,qmem,?_⟩⟩
        simp only [prepend,q,dest]
        congr 1
        · exact scoreEq.symm
        · simpa [pairs,Nat.add_assoc] using inkEq.symm

theorem prepend_injective (m g b : ℕ) : Function.Injective (prepend m g b) := by
  rintro ⟨w,c,a,z⟩ ⟨W,C,A,Z⟩ h
  simpa [prepend] using h

theorem distinct_paths (odd : Bool) (t : ℕ) {i : ℕ} (hi : i<234) : (draws odd t i).Nodup := by
  induction t generalizing i with
  | zero =>
    have hu := close_distinct i hi odd
    have h : (closes odd i).Nodup := hu.of_map _
    apply h.map
    rintro ⟨m,g,b⟩ ⟨n,G,B⟩ eq
    simpa using eq
  | succ t ih =>
    change ((moves i).flatMap _).Nodup
    rw [List.nodup_flatMap]
    constructor
    · rintro ⟨m,d,g,b⟩ e
      exact (ih ((table i hi).2.1 m d g b e).1).map (prepend_injective m g b)
    · have unique := distinct i hi
      rw [List.Nodup,List.pairwise_map] at unique
      apply unique.imp
      rintro ⟨m,d,g,b⟩ ⟨n,D,G,B⟩ ne
      rw [Function.onFun,List.disjoint_iff_ne]
      intro u hu v hv eq
      obtain ⟨U,_,rfl⟩ := List.mem_map.1 hu
      obtain ⟨V,_,rfl⟩ := List.mem_map.1 hv
      exact ne (List.cons.inj (congrArg Trace.left eq)).1

end SixFoldPaths
