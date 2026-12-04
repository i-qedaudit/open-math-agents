import SixWhiteColumns

/-! Finite column strips for the six-row transfer. Decimal digits index the ten permitted columns,
with the leftmost column in the units position. Each column mask uses one bit per row. -/
namespace SixStripData
open SixWhiteColumns

def digit (x j : ℕ) := x/10^j%10
def col (x j : ℕ) := columns[digit x j]?.getD 0
def flip (d : ℕ) := [3,2,1,0,6,5,4,8,7,9][d]?.getD 0
def reflect (x : ℕ) := flip (digit x 3)+10*flip (digit x 2)+100*flip (digit x 1)+1000*flip (digit x 0)
def blackMask (x : ℕ) := 63 ^^^ x
def disjoint (x y : ℕ) := (x &&& y)==0
def overlap (x y : ℕ) := !disjoint x y
def noHole (a b c : ℕ) := (blackMask a &&& b &&& blackMask c)==0

def bandOK (x : ℕ) :=
  let a := col x 0
  let b := col x 1
  let c := col x 2
  let d := col x 3
  overlap a b && overlap b c && overlap c d && (a &&& b &&& c &&& d)==0 &&
    noHole a b c && noHole a b d && noHole a c d && noHole b c d

def frameOK (x : ℕ) :=
  let a := col x 0
  let b := col x 1
  let c := col x 2
  (a &&& b)==a && (b &&& c)==b

def ordered (x y : ℕ) :=
  let b := blackMask (col x 1)
  let c := blackMask (col x 2)
  let d := blackMask (col x 3)
  let r := blackMask (col y 0)
  let s := blackMask (col y 1)
  let t := blackMask (col y 2)
  overlap (col x 3) (col y 0) && disjoint (b ||| c ||| d) r && disjoint (c ||| d) s && disjoint d t

def starts (f x : ℕ) := overlap (col f 2) (col x 0) &&
  disjoint (blackMask (col f 0)) (blackMask (col x 0)) &&
  disjoint (blackMask (col f 1)) (blackMask (col x 1)) &&
  disjoint (blackMask (col f 2)) (blackMask (col x 2))

def dark (d : ℕ) := if d<4 then 3 else if d<7 then 2 else if d<9 then 1 else 0
def borderDark (f : ℕ) := dark (digit f 0)+dark (digit f 1)+dark (digit f 2)
def excess (x : ℕ) := borderDark x+dark (digit x 3)-6

def bands : List ℕ := [
  13,23,43,53,63,73,83,93,113,123,133,136,138,139,153,163,
  183,223,233,236,238,239,263,413,423,433,436,438,439,443,453,463,
  473,483,493,523,533,536,538,539,553,563,583,633,636,638,639,663,
  723,733,736,738,739,753,763,773,783,793,833,836,838,839,863,883,
  933,936,938,939,963,983,993,3100,3104,3107,3109,3110,3140,3200,3204,3207,
  3209,3210,3220,3240,3250,3270,3310,3320,3340,3350,3360,3370,3380,3390,3400,3404,
  3407,3409,3440,3500,3504,3507,3509,3510,3540,3550,3570,3600,3604,3607,3609,3610,
  3620,3640,3650,3660,3670,3680,3690,3700,3704,3707,3709,3740,3770,3800,3804,3807,
  3809,3810,3840,3850,3870,3880,3890,3900,3904,3907,3909,3940,3970,3990,4013,4023,
  4043,4053,4063,4073,4083,4093,6310,6320,6340,6350,6360,6370,6380,6390,7013,7023,
  7043,7053,7063,7073,7083,7093,8310,8320,8340,8350,8360,8370,8380,8390,9013,9023,
  9043,9053,9063,9073,9083,9093,9310,9320,9340,9350,9360,9370,9380,9390]

def frames : List ℕ := [
  0,111,222,333,400,411,440,441,444,511,522,551,552,555,622,633,
  662,663,666,700,711,722,740,741,744,751,752,755,770,771,772,774,
  775,777,811,822,833,851,852,855,862,863,866,881,882,883,885,886,
  888,900,911,922,933,940,941,944,951,952,955,962,963,966,970,971,
  972,974,975,977,981,982,983,985,986,988,990,991,992,993,994,995,
  996,997,998,999]

def centers : List ℕ := [
  123,463,553,783,993,3210,3550,3640,3870,3990]

def liveBands : List ℕ := [
  9043,9073,9093,9360,9380,9390]



theorem centers_exact : bands.filter (fun x => x==reflect x)=centers := by decide +kernel

set_option maxRecDepth 16000 in
theorem frames_exact : (List.range 1000).filter frameOK=frames := by decide +kernel

/-- The 10000 words are checked in groups to keep the kernel evaluations bounded. -/
def batch (i : ℕ) := ((List.range 100).map (fun j => 100*i+j)).filter bandOK
def cached (i : ℕ) := bands.filter (fun j => j/100==i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem band_batches : ∀ i : Fin 100, batch i=cached i := by
  intro i
  fin_cases i <;> decide +kernel

theorem bands_exact {x : ℕ} (hx : x<10000) : bandOK x=true ↔ x ∈ bands := by
  have ix : x/100<100 := by omega
  have eq := band_batches ⟨_,ix⟩
  change batch (x/100)=cached (x/100) at eq
  have seen : x ∈ (List.range 100).map (fun j => 100*(x/100)+j) :=
    List.mem_map.mpr ⟨x%100,List.mem_range.mpr (by omega),by omega⟩
  have same : x ∈ batch (x/100) ↔ x ∈ cached (x/100) := by rw [eq]
  simpa [batch,cached,seen] using same

end SixStripData
