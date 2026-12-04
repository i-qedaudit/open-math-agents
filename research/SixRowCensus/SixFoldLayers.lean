import SixFoldStats

/-! A finite transfer graph. Optimal ties accumulate their full black-pair histograms. -/
namespace SixFoldLayers
open SixFoldStats
abbrev Edge := ℕ × ℕ × ℕ
abbrev Graph := Array (List Edge)
abbrev Layer := Array Result

def entry (v : Layer) (i : ℕ) : Result := v[i]?.getD none

def collect (v : Layer) : List Edge → Result
  | [] => none
  | (i,g,b)::rest => merge (travel g b (entry v i)) (collect v rest)

def advance (graph : Graph) (v : Layer) : Layer := graph.map (collect v)

def layers (graph : Graph) (ends : Layer) : ℕ → Layer
  | 0 => ends
  | t+1 => advance graph (layers graph ends t)

def agreement (a b c : Layer) := ∀ i, Aligned (entry a i) (entry b i) (entry c i)

theorem collect_agrees {a b c : Layer} (h : agreement a b c) (es : List Edge) :
    Aligned (collect a es) (collect b es) (collect c es) := by
  induction es with
  | nil => exact .empty
  | cons e es ih => exact merge_aligned (travel_aligned _ _ (h e.1)) ih

theorem advance_agrees {a b c : Layer} (graph : Graph) (h : agreement a b c) :
    agreement (advance graph a) (advance graph b) (advance graph c) := by
  intro i
  simp only [advance,entry,Array.getElem?_map]
  cases get : graph[i]? with
  | none => exact .empty
  | some es => exact collect_agrees h es

theorem forever {graph : Graph} {ends : Layer} {t : ℕ}
    (seed : agreement (layers graph ends t) (layers graph ends (t+2)) (layers graph ends (t+4))) (k : ℕ) :
    agreement (layers graph ends (t+k)) (layers graph ends (t+k+2)) (layers graph ends (t+k+4)) := by
  induction k with
  | zero => exact seed
  | succ k ih =>
    rw [show t+(k+1)=t+k+1 by omega,show t+k+1+2=t+k+2+1 by omega,
      show t+k+1+4=t+k+4+1 by omega]
    exact advance_agrees graph ih

def checked (a b c : Layer) : Bool :=
  a.size==b.size && a.size==c.size &&
  (List.range a.size).all (fun i => certifies (entry a i) (entry b i) (entry c i))

theorem checked_sound {a b c : Layer} (h : checked a b c=true) : agreement a b c := by
  obtain ⟨⟨ab,ac⟩,inside⟩ := (show (a.size=b.size ∧ a.size=c.size) ∧ _ from by simpa [checked,List.all_eq_true] using h)
  intro i
  by_cases hi : i<a.size
  · exact certifies_sound (inside i hi)
  · simp [entry,Array.getElem?_eq_none (by omega : a.size ≤ i),
      Array.getElem?_eq_none (by omega : b.size ≤ i),Array.getElem?_eq_none (by omega : c.size ≤ i),Aligned.empty]

end SixFoldLayers
