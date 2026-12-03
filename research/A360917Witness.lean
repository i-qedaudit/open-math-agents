import A360917

/-! Explicit optimal cell masks for height 13. The paper proves that the
frontier test below recognizes the induced paths in a rectangular grid. -/

namespace GridSnake13.Witness

inductive Profile where
  | live (cells : List Nat) (components : Nat)
  | finished
  | invalid
  deriving DecidableEq, Repr, Lean.ToExpr

def initial : Profile := .live (List.replicate 13 0) 0

def rename : List Nat → List Nat → List Nat × Nat
  | [], seen => ([], seen.length)
  | s :: ss, seen =>
    let old := s / 2
    let names := if old = 0 ∨ old ∈ seen then seen else seen ++ [old]
    let code := if old = 0 then s else 2 * (names.idxOf old + 1) + s % 2
    let (tail, count) := rename ss names
    (code :: tail, count)

def canonical (cells : List Nat) (expected : Nat) : Profile :=
  let (next, count) := rename cells []
  if count = expected then .live next count else if expected = 1 then .finished else .invalid

def cell (st : Profile) (row : Nat) (take : Bool) : Profile :=
  match st with
  | .invalid => .invalid
  | .finished => if take then .invalid else .finished
  | .live cells count =>
    if !take then canonical (cells.set row 0) count else
    let left := cells.getD row 0
    let below := if row = 0 then 0 else cells.getD (row - 1) 0
    let a := left / 2
    let b := below / 2
    if left = 1 ∨ below = 1 ∨ (a ≠ 0 ∧ a = b) then .invalid else
    let degree := (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)
    let label := if a ≠ 0 then a else if b ≠ 0 then b else count + 1
    let merged := if degree = 2 then cells.map (fun s =>
      if s / 2 = b then 2 * a + s % 2 else s) else cells
    let updated := if b = 0 then merged else merged.set (row - 1)
      (if below % 2 = 1 then 1 else 2 * label + 1)
    canonical (updated.set row (if degree = 2 then 1 else 2 * label + degree)) (count + 1 - degree)

def column (st : Profile) (mask : Nat) : Profile :=
  (List.range 13).foldl (fun s r => cell s r (mask.testBit r)) st

def runWord (st : Profile) (word : List Nat) : Profile := word.foldl column st

theorem runWord_append (st : Profile) (u v : List Nat) :
    runWord st (u ++ v) = runWord (runWord st u) v := List.foldl_append

private theorem rowStep (x y z : Profile) (row : Nat) (bit : Bool)
    (prior : x = y) (localStep : cell y row bit = z) : cell x row bit = z :=
  prior ▸ localStep

private theorem colStep (x y z : Profile) (mask : Nat)
    (prior : x = y) (localStep : column y mask = z) : column x mask = z :=
  prior ▸ localStep

/- The elaborator proposes a literal intermediate state at each square.
   Every transition equality in the proof term is checked by kernel reduction. -/
open Lean Elab Term Meta in
private meta def gridProof (masks : List Nat) (wordExpr : Expr) : MetaM Expr := do
  let mut state := initial
  let mut wordStart := Lean.mkConst ``initial
  let mut wordProof ← mkEqRefl wordStart
  for m in masks do
    let before := toExpr state
    let mut rowStart := before
    let mut rowProof ← mkEqRefl before
    for r in [:13] do
      let old := toExpr state
      let bit := m.testBit r
      state := cell state r bit
      let next := toExpr state
      rowProof := mkAppN (Lean.mkConst ``rowStep)
        #[rowStart, old, next, toExpr r, toExpr bit, rowProof, ← mkEqRefl next]
      rowStart := mkApp3 (Lean.mkConst ``cell) rowStart (toExpr r) (toExpr bit)
    let next := toExpr state
    wordProof := mkAppN (Lean.mkConst ``colStep)
      #[wordStart, before, next, toExpr m, wordProof, rowProof]
    wordStart := mkApp2 (Lean.mkConst ``column) wordStart (toExpr m)
  let result := mkApp2 (Lean.mkConst ``runWord) (Lean.mkConst ``initial) wordExpr
  mkExpectedTypeHint wordProof (← mkEq result (toExpr state))

syntax (name := gridProofSyntax) "gridProof% " term:max : term

open Lean Elab Term Meta in
@[term_elab gridProofSyntax]
unsafe def elabGridProof : TermElab
  | `(gridProof% $word) => fun _ => do
    let type := toTypeExpr (List Nat)
    let expr ← instantiateMVars (← elabTermAndSynthesize word (some type))
    let masks ← evalExpr (List Nat) type expr
    gridProof masks expr
  | _ => fun _ => Elab.throwUnsupportedSyntax

def accepts (w : List Nat) : Bool :=
  match runWord initial w with
  | .finished => true
  | .live _ c => c == 1
  | .invalid => false

def maskWeight (m : Nat) : Nat := (List.range 13).countP (fun r => m.testBit r)
def weight (w : List Nat) : Nat := (w.map maskWeight).sum
def fits (w : List Nat) : Bool := w.all fun m => m < 8192

@[simp] theorem weight_append (a b : List Nat) : weight (a ++ b) = weight a + weight b := by
  simp [weight]

@[simp] theorem fits_append (a b : List Nat) : fits (a ++ b) = (fits a && fits b) := by
  simp [fits]

def copies (b : List Nat) : ℕ → List Nat
  | 0 => []
  | k + 1 => copies b k ++ b

theorem repeated_profile {a b : List Nat}
    (h : runWord (runWord initial a) b = runWord initial a) (k : ℕ) :
    runWord initial (a ++ copies b k) = runWord initial a := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies, ← List.append_assoc, runWord_append, ih, h]

theorem repeated_data {b : List Nat} (hf : fits b = true) (k : ℕ) :
    (copies b k).length = k * b.length ∧ weight (copies b k) = k * weight b ∧
      fits (copies b k) = true := by
  induction k with
  | zero => simp [copies, weight, fits]
  | succ k ih => simp [copies, Nat.succ_mul, ih.1, ih.2.1, ih.2.2, hf]

theorem area_repeats {n : ℕ} (hn : 7 ≤ n) (k : ℕ) : area (n + k * 6) = area n + k * 48 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, area_period (by omega), ih, Nat.succ_mul, Nat.add_assoc]

/- The following two arrays are also read as JSON by A360917_geometry.py. -/

def shorts : List (List Nat) :=
[
  [8191],
  [6007, 7645],
  [7167, 5633, 7679],
  [7103, 5857, 5405, 7671],
  [7615, 5985, 4317, 5941, 7655],
  [7679, 5889, 6395, 3470, 5489, 7647],
  [8063, 4545, 7739, 874, 7643, 5685, 7143],
  [7647, 5489, 3343, 7032, 5831, 5565, 5475, 7646],
  [7615, 5985, 6365, 2997, 6759, 5848, 5519, 5489, 7647],
  [7615, 5985, 6365, 2997, 6765, 5851, 5554, 5987, 6365, 4023],
  [7615, 5985, 6367, 2992, 6767, 5849, 7607, 868, 7879, 4537, 8047],
  [7647, 5425, 5999, 6360, 2999, 6765, 5851, 7606, 868, 7879, 4537, 8047],
  [8063, 4545, 7739, 874, 7499, 5485, 5558, 5851, 7021, 2485, 6365, 5987, 7614],
  [7679, 5889, 6399, 2944, 6775, 5845, 3509, 7021, 5851, 7606, 868, 7879, 4537, 8047],
  [7679, 5377, 6015, 6336, 3007, 6753, 5855, 3504, 7023, 5849, 7607, 868, 7879, 4537, 8047],
  [7615, 5985, 6367, 2992, 6767, 5849, 7607, 876, 7896, 4535, 8045, 219, 7602, 5987, 6365, 4023],
  [7615, 5985, 6367, 2992, 6767, 5849, 7607, 876, 7896, 4535, 5997, 5339, 7606, 868, 7879, 4537, 8047],
  [7647, 5425, 5999, 6360, 2999, 6765, 5851, 7606, 876, 7896, 4535, 5997, 5339, 7606, 868, 7879, 4537, 8047],
  [7679, 5889, 6399, 2944, 6783, 5825, 3519, 7008, 5855, 7601, 879, 7896, 4535, 8045, 219, 7602, 5987, 6365, 4023],
  [7679, 5889, 6399, 2944, 6783, 5825, 3519, 7008, 5855, 7601, 879, 7896, 4535, 5997, 5339, 7606, 868, 7879, 4537, 8047],
  [7679, 5377, 6015, 6336, 3007, 6753, 5855, 3504, 7023, 5849, 7607, 876, 7896, 4535, 5997, 5339, 7606, 868, 7879, 4537, 8047],
  [7615, 5985, 6367, 2992, 6767, 5849, 7607, 876, 7896, 4535, 8045, 219, 7602, 5987, 6365, 2997, 6765, 5851, 5554, 5987, 6365, 4023],
  [7615, 5985, 6367, 2992, 6767, 5849, 7607, 876, 7896, 4535, 8045, 219, 7606, 5996, 6360, 2999, 6765, 5851, 7606, 868, 7879, 4537, 8047],
  [7647, 5425, 5999, 6360, 2999, 6765, 5851, 7606, 876, 7896, 4535, 8045, 219, 7606, 5996, 6360, 2999, 6765, 5851, 7606, 868, 7879, 4537, 8047],
  [7679, 5889, 6399, 2944, 6783, 5825, 3519, 7008, 5855, 7601, 879, 7896, 4535, 8045, 219, 7602, 5987, 6365, 2997, 6765, 5851, 5554, 5987, 6365, 4023],
  [7679, 5889, 6399, 2944, 6783, 5825, 3519, 7008, 5855, 7601, 879, 7896, 4535, 8045, 219, 7606, 5996, 6360, 2999, 6765, 5851, 7606, 868, 7879, 4537, 8047],
  [7679, 5889, 6383, 2984, 6767, 5825, 7615, 864, 7903, 4529, 7023, 2776, 6839, 5805, 3499, 7018, 5851, 7601, 879, 7896, 4535, 8045, 219, 7602, 5987, 6365, 4023],
  [7615, 5985, 6367, 2992, 6767, 5849, 7607, 876, 7896, 4535, 8045, 219, 7606, 5996, 6360, 2999, 6765, 5851, 7606, 876, 7896, 4535, 8045, 219, 7602, 5987, 6365, 4023],
  [7615, 5985, 6367, 2992, 6767, 5849, 7607, 876, 7896, 4535, 8045, 219, 7606, 5996, 6360, 2999, 6765, 5851, 7606, 876, 7896, 4535, 5997, 5339, 7606, 868, 7879, 4537, 8047],
  [7647, 5425, 5999, 6360, 2999, 6765, 5851, 7606, 876, 7896, 4535, 8045, 219, 7606, 5996, 6360, 2999, 6765, 5851, 7606, 876, 7896, 4535, 5997, 5339, 7606, 868, 7879, 4537, 8047],
  [7679, 5889, 6399, 2944, 6783, 5825, 3519, 7008, 5855, 7601, 879, 7896, 4535, 8045, 219, 7606, 5996, 6360, 2999, 6765, 5851, 7606, 876, 7896, 4535, 8045, 219, 7602, 5987, 6365, 4023],
  [7679, 5889, 6399, 2944, 6783, 5825, 3519, 7008, 5855, 7601, 879, 7896, 4535, 8045, 219, 7606, 5996, 6360, 2999, 6765, 5851, 7606, 876, 7896, 4535, 5997, 5339, 7606, 868, 7879, 4537, 8047]
]

def pieces : List (List (List Nat)) :=
[
  [[7647, 5425, 5999, 6360, 2999, 6765, 5851, 7606], [876, 7896, 4535, 5997, 5339, 7606], [868, 7879, 4537, 8047]],
  [[7679, 5889, 6399, 2944, 6783, 5825, 3519, 7008, 5855, 7601, 879, 7896, 4535, 8045, 219, 7602, 5987], [6365, 2997, 6765, 5851, 5554, 5987], [6365, 4023]],
  [[7679, 5889, 6399, 2944, 6783, 5825, 3519, 7008, 5855, 7601, 879, 7896, 4535, 8045, 219, 7606, 5996, 6360, 2999, 6765, 5851, 7606], [876, 7896, 4535, 5997, 5339, 7606], [868, 7879, 4537, 8047]],
  [[7679, 5889, 6399, 2944, 6783, 5825, 5563, 5994, 6363, 2993, 6767, 5848, 7607, 877, 7899, 4534, 7020, 2776, 6839, 5805, 3499, 7018, 5851, 7601, 879, 7896, 4535, 8045, 219, 7602, 5987], [6365, 2997, 6765, 5851, 5554, 5987], [6365, 4023]],
  [[7615, 5985, 6367, 2992, 6767, 5849, 7607, 876, 7896, 4535, 8045, 219, 7602, 5987], [6365, 2997, 6765, 5851, 5554, 5987], [6365, 4023]],
  [[7615, 5985, 6367, 2992, 6767, 5849, 7607, 876, 7896, 4535, 8045, 219, 7606, 5996, 6360, 2999, 6765, 5851, 7606], [876, 7896, 4535, 5997, 5339, 7606], [868, 7879, 4537, 8047]]
]

structure Family where
  left : List Nat
  block : List Nat
  right : List Nat
  deriving Inhabited

def family (r : Nat) : Family :=
  let row := pieces[r]!
  ⟨row[0]!, row[1]!, row[2]!⟩

def Checked (n : ℕ) (w : List Nat) : Prop :=
  w.length = n ∧ weight w = area n ∧ fits w = true ∧ accepts w = true

def CheckedFamily (r : ℕ) : Prop :=
  let f := family r
  let n := (f.left ++ f.right).length
  7 ≤ n ∧ n ≤ 33 ∧ n % 6 = r ∧ f.block.length = 6 ∧ weight f.block = 48 ∧
    fits f.block = true ∧ Checked n (f.left ++ f.right) ∧
    runWord (runWord initial f.left) f.block = runWord initial f.left

instance (n : ℕ) (w : List Nat) : Decidable (Checked n w) := by unfold Checked; infer_instance
instance (r : ℕ) : Decidable (CheckedFamily r) := by unfold CheckedFamily; dsimp only; infer_instance

local macro "checkWord " w:term:max : tactic =>
  `(tactic| (
    refine ⟨by decide, by decide, by decide, ?_⟩
    change accepts $w = true
    unfold accepts
    rw [gridProof% $w] <;> rfl))

local macro "checkFamily " r:term:max : tactic =>
  `(tactic| (
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · checkWord ((family $r).left ++ (family $r).right)
    · change runWord (runWord initial (family $r).left) (family $r).block =
        runWord initial (family $r).left
      rw [← runWord_append, gridProof% ((family $r).left ++ (family $r).block),
        gridProof% ((family $r).left)] <;> rfl))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 24000000 in
theorem small_boards : ∀ i : Fin 32, Checked (i.val + 1) (shorts[i.val]!) := by
  intro i
  fin_cases i
  · checkWord (shorts[0]!)
  · checkWord (shorts[1]!)
  · checkWord (shorts[2]!)
  · checkWord (shorts[3]!)
  · checkWord (shorts[4]!)
  · checkWord (shorts[5]!)
  · checkWord (shorts[6]!)
  · checkWord (shorts[7]!)
  · checkWord (shorts[8]!)
  · checkWord (shorts[9]!)
  · checkWord (shorts[10]!)
  · checkWord (shorts[11]!)
  · checkWord (shorts[12]!)
  · checkWord (shorts[13]!)
  · checkWord (shorts[14]!)
  · checkWord (shorts[15]!)
  · checkWord (shorts[16]!)
  · checkWord (shorts[17]!)
  · checkWord (shorts[18]!)
  · checkWord (shorts[19]!)
  · checkWord (shorts[20]!)
  · checkWord (shorts[21]!)
  · checkWord (shorts[22]!)
  · checkWord (shorts[23]!)
  · checkWord (shorts[24]!)
  · checkWord (shorts[25]!)
  · checkWord (shorts[26]!)
  · checkWord (shorts[27]!)
  · checkWord (shorts[28]!)
  · checkWord (shorts[29]!)
  · checkWord (shorts[30]!)
  · checkWord (shorts[31]!)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem six_blocks : ∀ r : Fin 6, CheckedFamily r.val := by
  intro r
  fin_cases r
  · checkFamily 0
  · checkFamily 1
  · checkFamily 2
  · checkFamily 3
  · checkFamily 4
  · checkFamily 5

theorem family_word {r : ℕ} (h : CheckedFamily r) (k : ℕ) :
    let f := family r
    let n := (f.left ++ f.right).length
    Checked (n + k * 6) ((f.left ++ copies f.block k) ++ f.right) := by
  dsimp only
  obtain ⟨hn, _, _, hl, hw, hf, hbase, hp⟩ := h
  obtain ⟨_, hbWeight, hbFits, hbAccept⟩ := hbase
  obtain ⟨l, w, ok⟩ := repeated_data hf k
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, l, hl]
    omega
  · rw [weight_append] at hbWeight
    rw [weight_append, weight_append, w, hw, area_repeats hn k]
    omega
  · simpa only [fits_append, ok, Bool.and_true] using hbFits
  · unfold accepts at hbAccept ⊢
    rw [runWord_append, repeated_profile hp k, ← runWord_append]
    exact hbAccept

theorem explicit_words (n : ℕ) (hn : 1 ≤ n) : ∃ w : List Nat, Checked n w := by
  by_cases small : n ≤ 32
  · let i : Fin 32 := ⟨n - 1, by omega⟩
    refine ⟨shorts[i.val]!, ?_⟩
    have e : i.val + 1 = n := by dsimp [i]; omega
    simpa only [e] using small_boards i
  · let r : Fin 6 := ⟨n % 6, Nat.mod_lt _ (by decide)⟩
    have h := six_blocks r
    let m := ((family r.val).left ++ (family r.val).right).length
    have hm : m ≤ 33 := h.2.1
    have hr : m % 6 = n % 6 := h.2.2.1
    let k := (n - m) / 6
    have e : m + k * 6 = n := by dsimp [k]; omega
    let f := family r.val
    refine ⟨(f.left ++ copies f.block k) ++ f.right, ?_⟩
    exact e ▸ family_word h k

end GridSnake13.Witness
