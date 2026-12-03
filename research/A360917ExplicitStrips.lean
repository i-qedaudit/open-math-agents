import A360917Witness

/-! Explicit attaining masks for the height-14 and height-15 grid formulas. -/

namespace FixedStripWitness

open GridSnake13.Witness (Profile cell copies)

def empty (h : ℕ) : Profile := .live (List.replicate h 0) 0
def column (h : ℕ) (s : Profile) (mask : ℕ) : Profile :=
  (List.range h).foldl (fun p r => cell p r (mask.testBit r)) s
def scan (h : ℕ) (s : Profile) (word : List ℕ) : Profile := word.foldl (column h) s

theorem scan_append (h : ℕ) (s : Profile) (a b : List ℕ) :
    scan h s (a ++ b) = scan h (scan h s a) b := List.foldl_append

def accepts (h : ℕ) (word : List ℕ) : Bool :=
  match scan h (empty h) word with
  | .finished => true
  | .live _ c => c == 1
  | .invalid => false

def weight (h : ℕ) (word : List ℕ) : ℕ :=
  (word.map fun mask => (List.range h).countP (fun r => mask.testBit r)).sum
def fits (h : ℕ) (word : List ℕ) : Bool := word.all fun mask => mask < 2 ^ h

@[simp] theorem weight_append (h : ℕ) (a b : List ℕ) :
    weight h (a ++ b) = weight h a + weight h b := by simp [weight]
@[simp] theorem fits_append (h : ℕ) (a b : List ℕ) :
    fits h (a ++ b) = (fits h a && fits h b) := by simp [fits]

private theorem rowStep (x y z : Profile) (r : ℕ) (b : Bool)
    (prior : x = y) (localStep : cell y r b = z) : cell x r b = z := prior ▸ localStep
private theorem colStep (h : ℕ) (x y z : Profile) (m : ℕ)
    (prior : x = y) (localStep : column h y m = z) : column h x m = z := prior ▸ localStep

/- Propose a literal result for each single-cell update. The proof term passes
each of these equalities to the kernel as a separate definitional reduction. -/
open Lean Elab Term Meta in
private meta def scanProof (h : ℕ) (word : List ℕ) (e : Expr) : MetaM Expr := do
  let he := toExpr h
  let mut state := empty h
  let mut x := mkApp (Lean.mkConst ``empty) he
  let mut proof ← mkEqRefl x
  for m in word do
    let before := toExpr state
    let mut rx := before
    let mut rp ← mkEqRefl before
    for r in [:h] do
      let old := toExpr state
      let b := m.testBit r
      state := cell state r b
      let now := toExpr state
      rp := mkAppN (Lean.mkConst ``rowStep) #[rx,old,now,toExpr r,toExpr b,rp,← mkEqRefl now]
      rx := mkApp3 (Lean.mkConst ``cell) rx (toExpr r) (toExpr b)
    proof := mkAppN (Lean.mkConst ``colStep) #[he,x,before,toExpr state,toExpr m,proof,rp]
    x := mkApp3 (Lean.mkConst ``column) he x (toExpr m)
  let actual := mkApp3 (Lean.mkConst ``scan) he (mkApp (Lean.mkConst ``empty) he) e
  mkExpectedTypeHint proof (← mkEq actual (toExpr state))

syntax (name := stripProofSyntax) "stripProof% " num term:max : term

open Lean Elab Term Meta in
@[term_elab stripProofSyntax]
unsafe def elabStripProof : TermElab
  | `(stripProof% $h:num $w) => fun _ => do
    let ty := toTypeExpr (List Nat)
    let e ← instantiateMVars (← elabTermAndSynthesize w (some ty))
    scanProof h.getNat (← evalExpr (List Nat) ty e) e
  | _ => fun _ => Elab.throwUnsupportedSyntax

def area14 (n : ℕ) : ℕ :=
  if n < 18 then [0,14,21,30,38,46,55,64,72,82,89,98,107,115,123,134,142,150][n]!
  else 52 * (n / 6) + [3,12,20,30,38,47][n % 6]!

def area15 (n : ℕ) : ℕ :=
  if n < 26 then [0,15,23,32,41,49,59,68,77,87,96,105,115,123,134,142,152,162,171,179,190,199,208,218,227,235][n]!
  else 28 * (n / 3) + [3,12,22][n % 3]!

theorem area14_period {n : ℕ} (hn : 18 ≤ n) : area14 (n+6) = area14 n + 52 := by
  simp only [area14, if_neg (show ¬ n < 18 by omega), if_neg (show ¬ n+6 < 18 by omega)]
  rw [show (n+6)%6 = n%6 by omega, show (n+6)/6 = n/6+1 by omega]
  omega

theorem area15_period {n : ℕ} (hn : 26 ≤ n) : area15 (n+3) = area15 n + 28 := by
  simp only [area15, if_neg (show ¬ n < 26 by omega), if_neg (show ¬ n+3 < 26 by omega)]
  rw [show (n+3)%3 = n%3 by omega, show (n+3)/3 = n/3+1 by omega]
  omega

structure Rule where
  height : ℕ
  onset : ℕ
  shift : ℕ
  value : ℕ → ℕ
  step : ∀ n, onset ≤ n → value (n+6) = value n + shift

def rule14 : Rule := ⟨14,18,52,area14,fun _ hn => area14_period hn⟩
def rule15 : Rule := ⟨15,26,56,area15,fun n hn => by
  have first := area15_period hn
  have second := area15_period (n := n+3) (by omega)
  change area15 (n+3+3) = area15 n + 56
  omega⟩

def Checked (rule : Rule) (n : ℕ) (w : List ℕ) : Prop :=
  w.length = n ∧ weight rule.height w = rule.value n ∧ fits rule.height w = true ∧
    accepts rule.height w = true

structure Family where
  left : List ℕ
  block : List ℕ
  right : List ℕ

def family (pieces : List (List (List ℕ))) (r : ℕ) : Family :=
  let row := pieces[r]!
  ⟨row[0]!,row[1]!,row[2]!⟩

def CheckedFamily (rule : Rule) (pieces : List (List (List ℕ))) (cut r : ℕ) : Prop :=
  let f := family pieces r
  let n := (f.left ++ f.right).length
  rule.onset ≤ n ∧ n ≤ cut ∧ n % 6 = r ∧ f.block.length = 6 ∧
    weight rule.height f.block = rule.shift ∧ fits rule.height f.block = true ∧
    Checked rule n (f.left ++ f.right) ∧
    scan rule.height (scan rule.height (empty rule.height) f.left) f.block =
      scan rule.height (empty rule.height) f.left

theorem pump_scan (h : ℕ) {a b : List ℕ}
    (hp : scan h (scan h (empty h) a) b = scan h (empty h) a) (k : ℕ) :
    scan h (empty h) (a ++ copies b k) = scan h (empty h) a := by
  induction k with
  | zero => simp [copies]
  | succ k ih => rw [copies, ← List.append_assoc, scan_append, ih, hp]

theorem copy_data (h : ℕ) {b : List ℕ} (ok : fits h b = true) (k : ℕ) :
    (copies b k).length = k * b.length ∧ weight h (copies b k) = k * weight h b ∧
      fits h (copies b k) = true := by
  induction k with
  | zero => simp [copies,weight,fits]
  | succ k ih => simp [copies,Nat.succ_mul,ih.1,ih.2.1,ih.2.2,ok]

theorem values_repeat (rule : Rule) {n : ℕ} (hn : rule.onset ≤ n) (k : ℕ) :
    rule.value (n+k*6) = rule.value n + k*rule.shift := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, rule.step _ (by omega), ih, Nat.succ_mul, Nat.add_assoc]

theorem family_word {rule : Rule} {pieces : List (List (List ℕ))} {cut r : ℕ}
    (ok : CheckedFamily rule pieces cut r) (k : ℕ) :
    let f := family pieces r
    let n := (f.left ++ f.right).length
    Checked rule (n + k*6) ((f.left ++ copies f.block k) ++ f.right) := by
  dsimp only
  obtain ⟨hn,_,_,hl,hw,hf,hbase,hp⟩ := ok
  obtain ⟨_,bw,bf,ba⟩ := hbase
  obtain ⟨l,w,ok'⟩ := copy_data _ hf k
  refine ⟨?_,?_,?_,?_⟩
  · simp only [List.length_append,l,hl]; omega
  · rw [weight_append] at bw
    rw [weight_append,weight_append,w,hw,values_repeat _ hn k]; omega
  · simpa only [fits_append,ok',Bool.and_true] using bf
  · unfold accepts at ba ⊢
    rw [scan_append,pump_scan _ hp k,← scan_append]
    exact ba

theorem all_widths (rule : Rule) (words : List (List ℕ)) (pieces : List (List (List ℕ)))
    (cut : ℕ) (short : ∀ i : Fin (cut-1), Checked rule (i.val+1) (words[i.val]!))
    (blocks : ∀ r : Fin 6, CheckedFamily rule pieces cut r.val)
    (n : ℕ) (pos : 1 ≤ n) : ∃ w, Checked rule n w := by
  by_cases small : n < cut
  · let i : Fin (cut-1) := ⟨n-1,by omega⟩
    refine ⟨words[i.val]!,?_⟩
    have eq : i.val+1=n := by dsimp [i]; omega
    simpa only [eq] using short i
  · let r : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
    have certificate := blocks r
    let f := family pieces r.val
    let m := (f.left++f.right).length
    have large : m ≤ cut := certificate.2.1
    have residue : m % 6 = n % 6 := certificate.2.2.1
    let k := (n-m)/6
    have eq : m+k*6=n := by dsimp [k]; omega
    exact ⟨(f.left ++ copies f.block k) ++ f.right, eq ▸ family_word certificate k⟩

/- These literal arrays are also read by the independent grid-graph checker. -/

def shorts14 : List (List Nat) :=
[
  [16383],
  [12015, 15289],
  [14335, 11265, 15359],
  [15359, 9729, 11741, 15223],
  [14207, 11585, 11101, 10965, 15287],
  [15295, 10977, 6941, 12789, 11789, 15355],
  [14303, 11377, 15247, 1752, 15479, 9101, 16123],
  [15359, 9729, 11773, 15111, 1784, 15759, 9073, 16095],
  [15223, 11989, 12725, 5997, 13531, 11698, 11107, 10973, 15287],
  [15295, 10977, 11037, 11701, 14061, 6939, 11702, 13997, 6827, 3822],
  [15359, 11777, 12797, 5894, 13563, 11661, 15223, 1752, 15759, 9073, 16095],
  [15295, 11937, 12719, 5992, 13528, 11703, 7021, 14043, 11698, 11107, 10973, 15287],
  [15359, 11777, 12767, 5968, 13527, 11701, 7021, 14043, 11702, 11108, 11975, 12729, 8047],
  [15359, 11777, 12767, 5968, 13527, 11701, 15213, 1755, 15798, 9068, 7896, 12471, 11949, 15291],
  [15231, 11969, 12735, 5984, 13535, 11697, 15215, 1752, 15799, 9069, 16091, 434, 16227, 8413, 16311],
  [15231, 11969, 12735, 5984, 13535, 11697, 15215, 1752, 15799, 9069, 16091, 438, 15204, 11975, 12729, 8047],
  [14207, 11585, 15199, 1744, 15799, 9069, 16091, 438, 15212, 11992, 12727, 5997, 13531, 11698, 11107, 10973, 15287],
  [15359, 11777, 12767, 5968, 13527, 11701, 15213, 1755, 15798, 9068, 11992, 10679, 7021, 14043, 11698, 11107, 10973, 15287],
  [15231, 11969, 12735, 5984, 13535, 11697, 15215, 1752, 15799, 9069, 14043, 5554, 13667, 11613, 15191, 1752, 15759, 9073, 16095],
  [15231, 11969, 12735, 5984, 13535, 11697, 15215, 1752, 15799, 9069, 11995, 10386, 11995, 13165, 7606, 1755, 14957, 11829, 12757, 8055],
  [15231, 11969, 12735, 5984, 13535, 11697, 15215, 1752, 15799, 9069, 16091, 438, 15212, 11992, 12727, 5997, 13531, 11698, 11107, 10973, 15287],
  [15231, 11969, 12735, 5984, 13535, 11697, 15215, 1752, 15799, 9069, 16091, 434, 15203, 11997, 12725, 5997, 13531, 11702, 11108, 11975, 12729, 8047],
  [15231, 11969, 12735, 5984, 13535, 11697, 15215, 1752, 15799, 9069, 16091, 146, 16091, 9069, 15797, 1757, 15203, 11706, 14027, 4973, 12725, 11989, 15223],
  [15359, 11777, 12767, 5968, 13527, 11701, 15213, 1755, 15798, 9068, 11992, 10679, 7021, 14043, 11702, 15212, 1752, 15799, 9069, 16091, 434, 16227, 8413, 16311],
  [15231, 11969, 12735, 5984, 13535, 11697, 15215, 1752, 15799, 9069, 11995, 10678, 15212, 1752, 15799, 9069, 14043, 5554, 13667, 11613, 15191, 1752, 15759, 9073, 16095]
]

def pieces14 : List (List (List Nat)) :=
[
  [[15288, 11951, 12705, 4975], [14040, 11703, 11109, 11997, 12721, 4975], [14040, 11703, 11109, 11997, 12721, 4975, 14040, 11703, 7021, 14027, 11706, 11107, 10973, 15287]],
  [[15223, 11989, 12725, 5989, 13533, 11697], [15215, 1752, 7607, 4965, 14045, 11697], [15215, 1752, 15799, 9069, 14043, 5554, 13667, 11613, 15191, 1752, 15759, 9073, 16095]],
  [[15288, 11951, 12705, 4975], [14040, 11703, 11109, 11997, 12721, 4975], [14040, 11703, 7013, 14045, 11697, 15215, 1752, 15799, 9069, 16091, 146, 16091, 9069, 15797, 1757, 15203, 11698, 13531, 5997, 12725, 11989, 15223]],
  [[15223, 11989, 12725, 5989, 13533, 11697], [15215, 1752, 7607, 4965, 14045, 11697], [15215, 1752, 7607, 4965, 14045, 11697, 15215, 1752, 7607, 4973, 14043, 11698, 11107, 10973, 15287]],
  [[14782, 11107, 11997, 12725, 4965, 14045, 11697, 11119, 11992, 12727, 4965, 14045], [11697, 15215, 1752, 3511, 7013, 14045], [11697, 15215, 1752, 3511, 7021, 14027, 11706, 11107, 10973, 15287]],
  [[15223, 11989, 12725, 5989, 13533, 11697], [15215, 1752, 7607, 4965, 14045, 11697], [15215, 1752, 15799, 9069, 16091, 146, 16091, 9069, 15797, 1757, 15203, 11698, 13531, 5997, 12725, 11989, 15223]]
]

def shorts15 : List (List Nat) :=
[
  [32767],
  [30583, 24029],
  [28671, 22529, 30719],
  [28607, 14561, 18205, 32247],
  [28543, 22977, 22045, 21973, 30583],
  [30591, 21953, 13886, 25571, 23581, 30711],
  [28607, 22753, 30495, 3504, 30959, 18201, 32247],
  [30583, 21973, 22069, 23405, 27995, 13654, 21845, 30583],
  [30583, 21917, 22243, 23354, 28107, 9837, 25525, 23765, 30583],
  [32191, 18273, 30941, 3509, 30573, 22747, 28082, 13667, 21853, 30583],
  [30463, 23937, 25455, 11992, 27063, 23405, 30427, 3250, 30947, 18205, 32247],
  [30591, 23873, 25439, 11984, 27063, 23405, 14043, 28086, 23396, 22215, 21945, 30575],
  [28415, 23169, 30397, 3493, 31597, 18139, 23990, 21357, 24283, 16818, 23907, 21853, 30583],
  [30591, 23873, 25439, 11984, 27063, 23405, 14043, 28086, 23405, 30427, 3506, 31587, 18013, 31863],
  [30719, 21505, 24031, 25424, 11991, 27061, 23405, 30427, 3510, 31597, 18139, 15794, 24931, 23901, 30583],
  [30591, 21697, 23999, 25440, 11999, 27057, 23407, 30424, 3511, 31597, 18139, 32182, 868, 32455, 16825, 32623],
  [30591, 23873, 25437, 11989, 27061, 23405, 14043, 28082, 23395, 30429, 3509, 31597, 18139, 15794, 24931, 23901, 30583],
  [30591, 21697, 23999, 25440, 11999, 27057, 23407, 30424, 3511, 31597, 18139, 32182, 877, 32475, 16818, 23907, 21853, 30583],
  [30719, 21505, 24031, 25424, 11991, 27061, 23405, 30427, 3510, 31596, 18136, 23991, 21357, 14043, 28086, 23396, 22215, 21945, 30575],
  [30591, 23873, 25439, 11984, 27063, 23405, 14043, 28086, 23405, 30427, 3510, 31596, 18136, 23991, 21357, 30427, 3250, 30947, 18205, 32247],
  [30591, 21697, 23995, 25450, 11995, 27057, 23407, 30424, 3511, 31597, 18139, 23986, 21347, 14045, 28085, 23405, 22235, 23986, 16739, 23901, 30583],
  [30591, 21697, 23999, 25440, 11999, 27057, 23407, 30424, 3511, 31597, 18139, 32182, 876, 30424, 23991, 25453, 11995, 27062, 23396, 22215, 21945, 30575],
  [30591, 23873, 25439, 11984, 27063, 23405, 14043, 28082, 23395, 30429, 3509, 31597, 18139, 23986, 21347, 30429, 3509, 31597, 18139, 15794, 24931, 23901, 30583],
  [30591, 21697, 23999, 25440, 11999, 27057, 23407, 30424, 3511, 31597, 18139, 32182, 877, 30427, 23990, 25452, 11992, 27063, 23405, 30427, 3250, 30947, 18205, 32247],
  [30719, 21505, 24031, 25424, 11991, 27061, 23405, 30427, 3510, 31596, 18136, 23991, 21357, 14043, 28086, 23404, 30424, 3511, 31597, 18139, 32182, 868, 32455, 16825, 32623],
  [30591, 23873, 25439, 11984, 27063, 23405, 14043, 28086, 23405, 30427, 3510, 31596, 18136, 32183, 877, 30427, 23986, 25443, 11997, 27061, 23405, 22235, 23986, 16739, 23901, 30583],
  [30591, 21697, 23999, 25440, 11999, 27057, 23407, 30424, 3511, 31597, 18139, 32178, 867, 30429, 23989, 25453, 11995, 27058, 23395, 30429, 3509, 31597, 18139, 15794, 24931, 23901, 30583],
  [30591, 21697, 23999, 25440, 11999, 27057, 23407, 30424, 3511, 31597, 18139, 32182, 876, 30424, 23991, 25453, 11995, 27062, 23404, 30424, 3511, 31597, 18139, 32182, 868, 32455, 16825, 32623],
  [30591, 23873, 25439, 11984, 27063, 23405, 14043, 28086, 23404, 30424, 3511, 31597, 18139, 32178, 867, 30429, 23989, 25453, 11995, 27058, 23395, 30429, 3509, 31597, 18139, 15794, 24931, 23901, 30583],
  [30591, 21697, 23999, 25440, 11999, 27057, 23407, 30424, 3511, 31597, 18139, 32182, 877, 30427, 23990, 25452, 11992, 27063, 23405, 30427, 3506, 31587, 18141, 23989, 21357, 24283, 16818, 23907, 21853, 30583],
  [30591, 23873, 25439, 11984, 27063, 23405, 14043, 28082, 23395, 30429, 3509, 31597, 18139, 28082, 11107, 27357, 23221, 30381, 3499, 31594, 18139, 23985, 21359, 14040, 28087, 23405, 30427, 3250, 30947, 18205, 32247],
  [30591, 23873, 25439, 11984, 27063, 23405, 14043, 28086, 23405, 30427, 3510, 31596, 18136, 32183, 877, 30427, 23990, 25452, 11992, 27063, 23405, 22235, 23986, 25443, 11997, 27061, 23405, 22235, 23986, 16739, 23901, 30583],
  [30591, 21697, 23999, 25440, 11999, 27057, 23407, 30424, 3511, 31597, 18139, 32182, 876, 30424, 23991, 25453, 11995, 27058, 23395, 30429, 3509, 31597, 18139, 23986, 21347, 30429, 3509, 31597, 18139, 15794, 24931, 23901, 30583],
  [30591, 21697, 23999, 25440, 11999, 27057, 23407, 30424, 3511, 31597, 18139, 32182, 876, 30424, 23991, 25453, 11995, 27062, 23404, 30424, 3511, 31597, 18139, 32182, 876, 30424, 23991, 25453, 11995, 27062, 23396, 22215, 21945, 30575],
  [30591, 23873, 25439, 11984, 27063, 23405, 14043, 28086, 23404, 30424, 3511, 31597, 18139, 32182, 876, 30424, 23991, 25453, 11995, 27058, 23395, 30429, 3509, 31597, 18139, 23986, 21347, 30429, 3509, 31597, 18139, 15794, 24931, 23901, 30583],
  [30591, 21697, 23999, 25440, 11999, 27057, 23407, 30424, 3511, 31597, 18139, 32182, 877, 30427, 23990, 25452, 11992, 27063, 23405, 30427, 3510, 31596, 18136, 23991, 21357, 22235, 23986, 25443, 11997, 27061, 23405, 22235, 23986, 16739, 23901, 30583]
]

def pieces15 : List (List (List Nat)) :=
[
  [[30583, 23893, 25429, 9941, 28085, 23397], [22237, 23985, 25455, 9944, 28087, 23397], [22237, 23985, 25455, 9944, 28087, 23397, 22237, 23985, 25455, 9944, 28087, 23397, 22237, 23985, 25455, 9944, 28087, 23405, 14041, 28055, 23412, 22215, 21945, 30575]],
  [[30583, 23893, 25429, 9941, 28085, 23397], [22237, 23985, 25455, 9944, 28087, 23397], [22237, 23985, 25455, 9944, 28087, 23405, 14043, 28082, 23395, 30429, 3509, 31597, 18139, 28082, 11107, 27357, 23221, 30381, 3499, 7018, 30427, 19889, 23407, 14040, 28087, 23405, 30427, 3250, 30947, 18205, 32247]],
  [[30583, 23893, 25429, 9941, 28085, 23397], [22237, 23985, 25455, 9944, 28087, 23397], [22237, 23985, 25455, 9944, 28087, 23397, 22237, 23985, 25455, 9944, 28087, 23405, 14043, 28086, 23405, 22235, 21938, 21859, 21853, 30583]],
  [[31615, 20161, 29119, 5984, 13535, 28081, 23407], [30424, 3511, 7013, 30429, 19889, 23407], [30424, 3511, 15213, 9931, 28090, 23395, 30429, 3509, 15213, 9947, 28082, 23395, 30429, 3509, 31597, 18123, 15802, 24931, 23901, 30583]],
  [[30583, 23893, 25429, 9941, 28085, 23397], [22237, 23985, 25455, 9944, 28087, 23397], [22237, 23985, 25455, 9944, 28087, 23397, 14045, 28081, 23407, 30424, 3511, 31597, 18139, 28086, 11117, 27355, 23186, 30427, 3181, 31669, 18133, 31863]],
  [[30583, 23893, 25429, 9941, 28085, 23397], [22237, 23985, 25455, 9944, 28087, 23397], [22237, 23985, 25455, 9944, 28087, 23405, 22233, 23991, 25452, 9947, 28081, 23407, 22232, 23991, 25453, 9947, 28086, 23405, 22235, 21938, 23907, 16733, 32631]]
]

local macro "checkWord " h:num w:term:max : tactic =>
  `(tactic| (
    refine ⟨by decide,by decide,by decide,?_⟩
    change accepts $h $w = true
    unfold accepts
    rw [stripProof% $h $w] <;> rfl))

local macro "checkFamily " h:num pieces:ident r:num : tactic =>
  `(tactic| (
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_,?_⟩
    · checkWord $h ((family $pieces $r).left ++ (family $pieces $r).right)
    · change scan $h (scan $h (empty $h) (family $pieces $r).left) (family $pieces $r).block =
        scan $h (empty $h) (family $pieces $r).left
      rw [← scan_append,stripProof% $h ((family $pieces $r).left ++ (family $pieces $r).block),
        stripProof% $h ((family $pieces $r).left)] <;> rfl))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 32000000 in
theorem short_14 : ∀ i : Fin 25, Checked rule14 (i.val+1) (shorts14[i.val]!) := by
  intro i
  fin_cases i
  · checkWord 14 (shorts14[0]!)
  · checkWord 14 (shorts14[1]!)
  · checkWord 14 (shorts14[2]!)
  · checkWord 14 (shorts14[3]!)
  · checkWord 14 (shorts14[4]!)
  · checkWord 14 (shorts14[5]!)
  · checkWord 14 (shorts14[6]!)
  · checkWord 14 (shorts14[7]!)
  · checkWord 14 (shorts14[8]!)
  · checkWord 14 (shorts14[9]!)
  · checkWord 14 (shorts14[10]!)
  · checkWord 14 (shorts14[11]!)
  · checkWord 14 (shorts14[12]!)
  · checkWord 14 (shorts14[13]!)
  · checkWord 14 (shorts14[14]!)
  · checkWord 14 (shorts14[15]!)
  · checkWord 14 (shorts14[16]!)
  · checkWord 14 (shorts14[17]!)
  · checkWord 14 (shorts14[18]!)
  · checkWord 14 (shorts14[19]!)
  · checkWord 14 (shorts14[20]!)
  · checkWord 14 (shorts14[21]!)
  · checkWord 14 (shorts14[22]!)
  · checkWord 14 (shorts14[23]!)
  · checkWord 14 (shorts14[24]!)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem blocks_14 : ∀ r : Fin 6, CheckedFamily rule14 pieces14 26 r.val := by
  intro r
  fin_cases r
  · checkFamily 14 pieces14 0
  · checkFamily 14 pieces14 1
  · checkFamily 14 pieces14 2
  · checkFamily 14 pieces14 3
  · checkFamily 14 pieces14 4
  · checkFamily 14 pieces14 5

theorem attaining_14 (n : ℕ) (hn : 1 ≤ n) : ∃ w, Checked rule14 n w :=
  all_widths rule14 shorts14 pieces14 26 short_14 blocks_14 n hn

set_option maxRecDepth 30000 in
set_option maxHeartbeats 32000000 in
theorem short_15 : ∀ i : Fin 36, Checked rule15 (i.val+1) (shorts15[i.val]!) := by
  intro i
  fin_cases i
  · checkWord 15 (shorts15[0]!)
  · checkWord 15 (shorts15[1]!)
  · checkWord 15 (shorts15[2]!)
  · checkWord 15 (shorts15[3]!)
  · checkWord 15 (shorts15[4]!)
  · checkWord 15 (shorts15[5]!)
  · checkWord 15 (shorts15[6]!)
  · checkWord 15 (shorts15[7]!)
  · checkWord 15 (shorts15[8]!)
  · checkWord 15 (shorts15[9]!)
  · checkWord 15 (shorts15[10]!)
  · checkWord 15 (shorts15[11]!)
  · checkWord 15 (shorts15[12]!)
  · checkWord 15 (shorts15[13]!)
  · checkWord 15 (shorts15[14]!)
  · checkWord 15 (shorts15[15]!)
  · checkWord 15 (shorts15[16]!)
  · checkWord 15 (shorts15[17]!)
  · checkWord 15 (shorts15[18]!)
  · checkWord 15 (shorts15[19]!)
  · checkWord 15 (shorts15[20]!)
  · checkWord 15 (shorts15[21]!)
  · checkWord 15 (shorts15[22]!)
  · checkWord 15 (shorts15[23]!)
  · checkWord 15 (shorts15[24]!)
  · checkWord 15 (shorts15[25]!)
  · checkWord 15 (shorts15[26]!)
  · checkWord 15 (shorts15[27]!)
  · checkWord 15 (shorts15[28]!)
  · checkWord 15 (shorts15[29]!)
  · checkWord 15 (shorts15[30]!)
  · checkWord 15 (shorts15[31]!)
  · checkWord 15 (shorts15[32]!)
  · checkWord 15 (shorts15[33]!)
  · checkWord 15 (shorts15[34]!)
  · checkWord 15 (shorts15[35]!)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem blocks_15 : ∀ r : Fin 6, CheckedFamily rule15 pieces15 37 r.val := by
  intro r
  fin_cases r
  · checkFamily 15 pieces15 0
  · checkFamily 15 pieces15 1
  · checkFamily 15 pieces15 2
  · checkFamily 15 pieces15 3
  · checkFamily 15 pieces15 4
  · checkFamily 15 pieces15 5

theorem attaining_15 (n : ℕ) (hn : 1 ≤ n) : ∃ w, Checked rule15 n w :=
  all_widths rule15 shorts15 pieces15 37 short_15 blocks_15 n hn

end FixedStripWitness
