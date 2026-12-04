import OddFrameProfile
import SixStripTransfer
import SixColumnCoding

/-! The sixteen three-column bands of a saturated six-row grid with two spare cells per row. -/
namespace OddFrameData
open SixStripData (digit col flip dark borderDark blackMask disjoint noHole overlap)
open SixStripTransfer (normalize expand)

def frameOK (f : ℕ) := (col f 0 &&& col f 1)==col f 0
def bandOK (x : ℕ) := overlap (col x 0) (col x 1) && overlap (col x 1) (col x 2) &&
  (col x 0 &&& col x 1 &&& col x 2)==0 && noHole (col x 0) (col x 1) (col x 2)
def join (x y : ℕ) := disjoint (blackMask (col x 1) ||| blackMask (col x 2)) (blackMask (col y 0)) &&
  disjoint (blackMask (col x 2)) (blackMask (col y 1))
def starts (f x : ℕ) := disjoint (blackMask (col f 0)) (blackMask (col x 0)) &&
  disjoint (blackMask (col f 1)) (blackMask (col x 1))
def mirror (x : ℕ) := flip (digit x 2)+10*flip (digit x 1)+100*flip (digit x 0)
def core (x : ℕ) := if digit x 0=0 then 390 else 93
def twoInk (f : ℕ) := dark (digit f 0)+dark (digit f 1)
def excess (x : ℕ) := borderDark x-6
def widthAt (f i : ℕ) := if (col f 0).testBit i then 0 else if (col f 1).testBit i then 1 else 2
def thin (f : ℕ) := (List.range 6).all fun i => widthAt f i+widthAt f (5-i) ≤ 2

def frames : List ℕ := [0,11,22,33,40,41,44,51,52,55,62,63,66,70,71,72,74,75,77,81,82,83,85,86,88,
  90,91,92,93,94,95,96,97,98,99]
def bands : List ℕ := [13,23,43,53,63,73,83,93,310,320,340,350,360,370,380,390]
def centers : List ℕ := [53,93,350,390]
def live : List ℕ := [43,73,93,360,380,390]

set_option maxRecDepth 16000
theorem frames_exact : (List.range 100).filter frameOK=frames := by decide +kernel
theorem bands_exact : (List.range 1000).filter bandOK=bands := by decide +kernel
theorem centers_exact : bands.filter (fun x => mirror x==x)=centers := by decide +kernel
theorem live_exact : bands.filter (fun x => join x (mirror x))=live := by decide +kernel
theorem all_ink : ∀ x ∈ bands, mirror (mirror x)=x ∧ mirror x ∈ bands ∧
    6 ≤ borderDark x ∧ excess (mirror x)=excess x := by decide +kernel
theorem edge_type : ∀ x ∈ bands, ∀ y ∈ bands, join x y=true → x ∈ live ∧ core y=core x := by decide +kernel
theorem passes : ∀ x ∈ bands, ∀ y ∈ bands, join x y=true → y ∈ live → y=core x := by decide +kernel
theorem repeatable : ∀ x ∈ live, core x ∈ bands ∧ mirror (core x)=core x ∧ excess (core x)=0 ∧
    join x (mirror x)=true ∧ join x (core x)=true ∧ join (core x) (core x)=true ∧
    join (core x) (mirror x)=true := by decide +kernel

def seed (s : ℕ) (f : ℕ) :=
  if s=0 then (if thin f then [0] else [])
  else (if s=1 then centers else live).filter (starts f)
def labels (s : ℕ) := frames.flatMap fun f => (seed s f).map fun x => (f,x)
def weight (s : ℕ) (p : ℕ×ℕ) :=
  twoInk p.1+(if s=0 then 0 else if s=1 then excess p.2/2 else excess p.2)
def histogram (s : ℕ) : List ℕ :=
  if s=0 then [1,2,5,6,4,2,2] else if s=1 then [2,4,6,6,6,2,2] else [2,4,8,8,8,4,2]
theorem table_small : ∀ s : Fin 3, (labels s).Nodup ∧
    normalize ((labels s).map (weight s))=expand (histogram s) := by decide +kernel
theorem table (s : ℕ) : (labels s).Nodup ∧ normalize ((labels s).map (weight s))=expand (histogram s) := by
  match s with
  | 0 => exact table_small 0
  | 1 => exact table_small 1
  | _+2 => exact table_small 2

end OddFrameData
