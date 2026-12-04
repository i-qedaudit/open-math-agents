import SixFoldTable

/-! Transfer coefficients count distinct labeled paths at the largest attainable score. -/
namespace SixFoldCensus
open SixFoldStats SixFoldLayers SixFoldTable

structure Trace where
  left : List ℕ
  center : ℕ
  clues : ℕ
  pairs : ℕ
  deriving DecidableEq

def prepend (m g b : ℕ) (p : Trace) := Trace.mk (m::p.left) p.center (g+p.clues) (b+p.pairs)
def draws (odd : Bool) : ℕ → ℕ → List Trace
  | 0, i => (((centers odd)[i]?).getD []).map (fun (m,g,b) => ⟨[],m,g,b⟩)
  | t+1, i => ((arcs[i]?).getD []).flatMap fun (m,d,g,b) => (draws odd t d).map (prepend m g b)

def inBucket (h j : ℕ) (p : Trace) := decide (p.clues+1=h ∧ p.pairs=j)
def count (ps : List Trace) (h j : ℕ) := ps.countP (inBucket h j)
def contribution : Result → ℕ → ℕ → ℕ
  | none, _, _ => 0
  | some (a,p), h, j => if a+1=h then coefficient p j else 0
def records (v : Result) (ps : List Trace) :=
  (∀ p ∈ ps, p.clues+1 ≤ height v) ∧ ∀ h, height v ≤ h → ∀ j, count ps h j=contribution v h j

theorem height_merge (u v : Result) : height (merge u v)=max (height u) (height v) := by
  rcases u with _|⟨a,p⟩ <;> rcases v with _|⟨b,q⟩
  · rfl
  · simp [merge,height]
  · simp [merge,height]
  · rcases lt_trichotomy a b with ab|rfl|ba
    · simp [merge,ab,height,max_eq_right (by omega : a+1 ≤ b+1)]
    · simp [merge,height]
    · simp [merge,ba,show ¬a<b by omega,height,max_eq_left (by omega : b+1 ≤ a+1)]

theorem contribution_merge (u v : Result) {h : ℕ} (a : height u ≤ h) (b : height v ≤ h) (j : ℕ) :
    contribution (merge u v) h j=contribution u h j+contribution v h j := by
  rcases u with _|⟨x,p⟩ <;> rcases v with _|⟨y,q⟩
  · rfl
  · simp [merge,contribution]
  · simp [merge,contribution]
  · change x+1 ≤ h at a
    change y+1 ≤ h at b
    rcases lt_trichotomy x y with xy|rfl|yx
    · simp [merge,xy,contribution,show x+1 ≠ h by omega]
    · by_cases eq : x+1=h <;> simp [merge,contribution,eq,coefficient_add]
    · simp [merge,yx,show ¬x<y by omega,contribution,show y+1 ≠ h by omega]

theorem empty : records none [] := by simp [records,count,contribution,height]
theorem append {u v : Result} {ps qs : List Trace} (a : records u ps) (b : records v qs) :
    records (merge u v) (ps++qs) := by
  refine ⟨?_,?_⟩
  · intro p hp
    rw [height_merge]
    rcases List.mem_append.1 hp with left|right
    · exact (a.1 _ left).trans (le_max_left ..)
    · exact (b.1 _ right).trans (le_max_right ..)
  · intro h hh j
    rw [height_merge] at hh
    obtain ⟨large,larger⟩ := max_le_iff.1 hh
    rw [contribution_merge u v large larger,count,List.countP_append]
    exact congrArg₂ Nat.add (a.2 h large j) (b.2 h larger j)

theorem single (p : Trace) : records (some (p.clues,pad p.pairs [1])) [p] := by
  refine ⟨by simp [height],?_⟩
  intro h _ j
  simp only [count,List.countP_cons,List.countP_nil,inBucket,contribution,coefficient_pad]
  by_cases eq : p.clues+1=h <;> by_cases pos : p.pairs=j
  all_goals first | (subst j; simp [*,coefficient]) | (cases d : j-p.pairs with
    | zero => simp [*,show j<p.pairs by omega]
    | succ k => simp [*,coefficient,show ¬j<p.pairs by omega])

theorem shift {u : Result} {ps : List Trace} (ok : records u ps) (m g b : ℕ) :
    records (travel g b u) (ps.map (prepend m g b)) := by
  cases u with
  | none =>
    have zero : ps=[] := by
      cases ps with
      | nil => rfl
      | cons p ps => have bad := ok.1 p (by simp); simp [height] at bad
    simpa [zero,travel] using empty
  | some data =>
    obtain ⟨a,p⟩ := data
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      have low := ok.1 _ hx
      change x.clues+1 ≤ a+1 at low
      change g+x.clues+1 ≤ g+a+1
      omega
    · intro h hh j
      change g+a+1 ≤ h at hh
      have sub : a+1 ≤ h-g := by omega
      simp only [count,List.countP_map]
      by_cases small : j<b
      · have no (x : Trace) : (inBucket h j ∘ prepend m g b) x=false := by
          simp [inBucket,prepend,show b+x.pairs ≠ j by omega]
        rw [show (inBucket h j ∘ prepend m g b)=(fun _ => false) from funext no]
        simp [contribution,travel,coefficient_pad,small]
      · have test : inBucket h j ∘ prepend m g b=inBucket (h-g) (j-b) := by
          funext x
          have hc : (g+x.clues+1=h) ↔ (x.clues+1=h-g) := by omega
          have hb : b+x.pairs=j ↔ x.pairs=j-b := by omega
          simp only [Function.comp_apply,inBucket,prepend,hc,hb]
        rw [test]
        have ans := ok.2 (h-g) sub (j-b)
        change count ps (h-g) (j-b)=_
        rw [ans]
        simp only [contribution,travel,coefficient_pad,if_neg small]
        split_ifs <;> omega

theorem terminal_records (cs : List Closing) :
    records (terminal cs) (cs.map (fun (m,g,b) => ⟨[],m,g,b⟩)) := by
  induction cs with
  | nil => exact empty
  | cons c cs ih =>
    obtain ⟨m,g,b⟩ := c
    exact append (single ⟨[],m,g,b⟩) ih

theorem collect_records (v : Layer) (paths : ℕ → List Trace) (h : ∀ i, records (entry v i) (paths i)) (es : List Arc) :
    records (collect v (es.map Prod.snd))
      (es.flatMap (fun (m,d,g,b) => (paths d).map (prepend m g b))) := by
  induction es with
  | nil => exact empty
  | cons e es ih =>
    obtain ⟨m,d,g,b⟩ := e
    exact append (shift (h d) m g b) ih

theorem statistics (odd : Bool) (t i : ℕ) : records (entry (level odd t) i) (draws odd t i) := by
  induction t generalizing i with
  | zero =>
    simp only [level,layers,stops,entry,Array.getElem?_map,draws]
    cases (centers odd)[i]? with
    | none => exact empty
    | some cs => exact terminal_records cs
  | succ t ih =>
    simp only [level,layers,advance,graph,entry,Array.getElem?_map,draws]
    cases arcs[i]? with
    | none => exact empty
    | some es => exact collect_records _ (draws odd t) ih es

end SixFoldCensus
