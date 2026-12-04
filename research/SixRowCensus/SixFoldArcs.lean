import SixFoldCensus
import SixFoldColumns

/-! Edge labels are deterministic and the table contains every allowed move. -/
namespace SixFoldArcs
open SixFoldTable SixFoldColumns

def code (i : ℕ) := codes[i]?.getD 4096
def moves (i : ℕ) := arcs[i]?.getD []
def closes (odd : Bool) (i : ℕ) := (centers odd)[i]?.getD []
def options (odd : Bool) : List ℕ := if odd then [0,30,63] else [0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem table (i : ℕ) (hi : i<234) :
    (moves i).map Prod.fst=(0::palette).filter (possible (code i)) ∧
    (∀ m d g b, (m,d,g,b) ∈ moves i → d<234 ∧ code d=successor (code i) m ∧
      g=clueGain (code i) m ∧ b=ink m) ∧
    (∀ o, closes o i=((options o).filter (centered (code i) o)).map
      (fun m => (m,closeClues (code i) o m,closeInk o m))) := by
  have h := all_transitions ⟨i,hi⟩
  change (if (moves i).map Prod.fst != (0::palette).filter (possible (code i)) then false else
    if !((moves i).all fun (m,d,g,b) => d<234 && codes[d]?==some (successor (code i) m) &&
      g==clueGain (code i) m && b==ink m) then false else
    [false,true].all fun o => closes o i==((options o).filter (centered (code i) o)).map
      (fun m => (m,closeClues (code i) o m,closeInk o m)))=true at h
  split at h
  · contradiction
  rename_i first
  split at h
  · contradiction
  rename_i next
  have eq : (moves i).map Prod.fst=(0::palette).filter (possible (code i)) := by simpa using first
  refine ⟨eq,?_,?_⟩
  · intro m d g b mem
    have all := (show ∀ x ∈ moves i, (fun (m,d,g,b) => decide (d<234) && (codes[d]?==some (successor (code i) m)) &&
        (g==clueGain (code i) m) && (b==ink m)) x=true from by simpa [List.all_eq_true,and_assoc] using next)
    have datum := all (m,d,g,b) mem
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at datum
    obtain ⟨⟨⟨bound,dest⟩,gain⟩,black⟩ := datum
    exact ⟨bound,by simp [code,dest],gain,black⟩
  · intro o
    have h' := List.all_eq_true.1 h o (by cases o <;> simp)
    exact beq_iff_eq.mp h'

theorem legal_mask {s m : ℕ} (h : possible s m=true) : m ∈ 0::palette := by
  by_cases zero : m=0
  · simp [zero]
  · simp only [possible,if_neg zero,Bool.and_eq_true,List.contains_iff_mem] at h
    exact List.mem_cons_of_mem _ h.1.1

theorem possible_iff {i m : ℕ} (hi : i<234) :
    possible (code i) m=true ↔ ∃ d g b, (m,d,g,b) ∈ moves i := by
  have eq := (table i hi).1
  constructor
  · intro ok
    have mem : m ∈ (moves i).map Prod.fst := eq ▸ List.mem_filter.2 ⟨legal_mask ok,ok⟩
    obtain ⟨⟨key,d,g,b⟩,h,rfl⟩ := List.mem_map.1 mem
    exact ⟨d,g,b,h⟩
  · rintro ⟨d,g,b,h⟩
    have mem : m ∈ (moves i).map Prod.fst := List.mem_map.2 ⟨(m,d,g,b),h,rfl⟩
    exact (List.mem_filter.1 (eq ▸ mem)).2

theorem distinct (i : ℕ) (hi : i<234) : ((moves i).map Prod.fst).Nodup := by
  rw [(table i hi).1]
  exact (by decide : (0::palette).Nodup).filter _

theorem centered_option {s m : ℕ} {o : Bool} (h : centered s o m=true) : m ∈ options o := by
  cases o <;> by_cases z : m=0 <;> simp_all [centered,options]

theorem close_iff {i m g b : ℕ} {o : Bool} (hi : i<234) : (m,g,b) ∈ closes o i ↔
    centered (code i) o m=true ∧ g=closeClues (code i) o m ∧ b=closeInk o m := by
  rw [(table i hi).2.2 o]
  constructor
  · intro h
    obtain ⟨_,mem,eq⟩ := List.mem_map.1 h
    cases eq
    exact ⟨(List.mem_filter.1 mem).2,rfl,rfl⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact List.mem_map.2 ⟨m,List.mem_filter.2 ⟨centered_option ok,ok⟩,rfl⟩

theorem close_distinct (i : ℕ) (hi : i<234) (o : Bool) : ((closes o i).map Prod.fst).Nodup := by
  rw [(table i hi).2.2 o,List.map_map]
  change (List.map id _).Nodup
  rw [List.map_id]
  exact (show (options o).Nodup by cases o <;> decide).filter _

end SixFoldArcs
