import SixStripData

/-! Exact generating-function coefficients are stored as sorted lists of exponents with repetition. -/
namespace SixStripTransfer
open SixStripData
set_option maxHeartbeats 0
set_option maxRecDepth 32000

def insertExponent (t : ℕ) : List ℕ → List ℕ
  | [] => [t]
  | u::rest => if t ≤ u then t::u::rest else u::insertExponent t rest

def normalize (xs : List ℕ) := xs.foldr insertExponent []
abbrev Distribution := ℕ → List ℕ
def terminal (odd : Bool) (x : ℕ) :=
  if odd then normalize ((centers.filter (ordered x)).map (fun y => (excess y)/2))
  else if ordered x (reflect x) then [0] else []

def advance (v : Distribution) (x : ℕ) :=
  (bands.flatMap (fun y => if ordered x y then (v y).map (fun t => t+excess y) else [])) |> normalize
def stable (x : ℕ) := if x ∈ liveBands then [0,1,1,2,2] else []
def read (v : Distribution) :=
  (frames.flatMap (fun f => bands.flatMap (fun x => if starts f x then
    (v x).map (fun t => t+borderDark f+excess x) else []))) |> normalize

def iteration (odd : Bool) : ℕ → Distribution
  | 0 => terminal odd
  | n+1 => advance (iteration odd n)

def Verified (x : ℕ) := advance (terminal false) x=stable x ∧
  advance (terminal true) x=stable x ∧ advance stable x=stable x
instance (x : ℕ) : Decidable (Verified x) := by unfold Verified; infer_instance

def part0 : List ℕ := [13,23,43,53,63,73,83,93,113,123]
set_option maxRecDepth 16000 in
theorem check0 : ∀ x ∈ part0, Verified x := by decide +kernel

def part1 : List ℕ := [133,136,138,139,153,163,183,223,233,236]
set_option maxRecDepth 16000 in
theorem check1 : ∀ x ∈ part1, Verified x := by decide +kernel

def part2 : List ℕ := [238,239,263,413,423,433,436,438,439,443]
set_option maxRecDepth 16000 in
theorem check2 : ∀ x ∈ part2, Verified x := by decide +kernel

def part3 : List ℕ := [453,463,473,483,493,523,533,536,538,539]
set_option maxRecDepth 16000 in
theorem check3 : ∀ x ∈ part3, Verified x := by decide +kernel

def part4 : List ℕ := [553,563,583,633,636,638,639,663,723,733]
set_option maxRecDepth 16000 in
theorem check4 : ∀ x ∈ part4, Verified x := by decide +kernel

def part5 : List ℕ := [736,738,739,753,763,773,783,793,833,836]
set_option maxRecDepth 16000 in
theorem check5 : ∀ x ∈ part5, Verified x := by decide +kernel

def part6 : List ℕ := [838,839,863,883,933,936,938,939,963,983]
set_option maxRecDepth 16000 in
theorem check6 : ∀ x ∈ part6, Verified x := by decide +kernel

def part7 : List ℕ := [993,3100,3104,3107,3109,3110,3140,3200,3204,3207]
set_option maxRecDepth 16000 in
theorem check7 : ∀ x ∈ part7, Verified x := by decide +kernel

def part8 : List ℕ := [3209,3210,3220,3240,3250,3270,3310,3320,3340,3350]
set_option maxRecDepth 16000 in
theorem check8 : ∀ x ∈ part8, Verified x := by decide +kernel

def part9 : List ℕ := [3360,3370,3380,3390,3400,3404,3407,3409,3440,3500]
set_option maxRecDepth 16000 in
theorem check9 : ∀ x ∈ part9, Verified x := by decide +kernel

def part10 : List ℕ := [3504,3507,3509,3510,3540,3550,3570,3600,3604,3607]
set_option maxRecDepth 16000 in
theorem check10 : ∀ x ∈ part10, Verified x := by decide +kernel

def part11 : List ℕ := [3609,3610,3620,3640,3650,3660,3670,3680,3690,3700]
set_option maxRecDepth 16000 in
theorem check11 : ∀ x ∈ part11, Verified x := by decide +kernel

def part12 : List ℕ := [3704,3707,3709,3740,3770,3800,3804,3807,3809,3810]
set_option maxRecDepth 16000 in
theorem check12 : ∀ x ∈ part12, Verified x := by decide +kernel

def part13 : List ℕ := [3840,3850,3870,3880,3890,3900,3904,3907,3909,3940]
set_option maxRecDepth 16000 in
theorem check13 : ∀ x ∈ part13, Verified x := by decide +kernel

def part14 : List ℕ := [3970,3990,4013,4023,4043,4053,4063,4073,4083,4093]
set_option maxRecDepth 16000 in
theorem check14 : ∀ x ∈ part14, Verified x := by decide +kernel

def part15 : List ℕ := [6310,6320,6340,6350,6360,6370,6380,6390,7013,7023]
set_option maxRecDepth 16000 in
theorem check15 : ∀ x ∈ part15, Verified x := by decide +kernel

def part16 : List ℕ := [7043,7053,7063,7073,7083,7093,8310,8320,8340,8350]
set_option maxRecDepth 16000 in
theorem check16 : ∀ x ∈ part16, Verified x := by decide +kernel

def part17 : List ℕ := [8360,8370,8380,8390,9013,9023,9043,9053,9063,9073]
set_option maxRecDepth 16000 in
theorem check17 : ∀ x ∈ part17, Verified x := by decide +kernel

def part18 : List ℕ := [9083,9093,9310,9320,9340,9350,9360,9370,9380,9390]
set_option maxRecDepth 16000 in
theorem check18 : ∀ x ∈ part18, Verified x := by decide +kernel

theorem transitions {x : ℕ} (hx : x ∈ bands) : Verified x := by
  rw [show bands=part0++(part1++(part2++(part3++(part4++(part5++(part6++(part7++(part8++(part9++(part10++(part11++(part12++(part13++(part14++(part15++(part16++(part17++(part18)))))))))))))))))) by rfl] at hx
  simp only [List.mem_append] at hx
  rcases hx with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18
  · exact check0 x h0
  · exact check1 x h1
  · exact check2 x h2
  · exact check3 x h3
  · exact check4 x h4
  · exact check5 x h5
  · exact check6 x h6
  · exact check7 x h7
  · exact check8 x h8
  · exact check9 x h9
  · exact check10 x h10
  · exact check11 x h11
  · exact check12 x h12
  · exact check13 x h13
  · exact check14 x h14
  · exact check15 x h15
  · exact check16 x h16
  · exact check17 x h17
  · exact check18 x h18

theorem advance_congr {f g : Distribution} (eq : ∀ x ∈ bands, f x=g x) (x : ℕ) :
    advance f x=advance g x := by
  unfold advance
  apply congrArg normalize
  apply List.flatMap_congr
  intro y hy
  rw [eq y hy]

theorem fixed (odd : Bool) (m : ℕ) {x : ℕ} (hx : x ∈ bands) :
    iteration odd (m+1) x=stable x := by
  induction m generalizing x with
  | zero => cases odd <;> first | exact (transitions hx).1 | exact (transitions hx).2.1
  | succ m ih =>
    exact (advance_congr (fun z hz => ih hz) x).trans (transitions hx).2.2

theorem read_congr {f g : Distribution} (eq : ∀ x ∈ bands, f x=g x) : read f=read g := by
  unfold read
  apply congrArg normalize
  apply List.flatMap_congr
  intro _ _
  apply List.flatMap_congr
  intro x hx
  rw [eq x hx]

def expand (c : List ℕ) := (c.zipIdx).flatMap (fun t => List.replicate t.1 t.2)
def finalHistogram : List ℕ := [2,8,20,32,40,36,26,12,4]

set_option maxRecDepth 24000 in
theorem stable_read : read stable=expand finalHistogram := by decide +kernel
set_option maxRecDepth 24000 in
theorem short_even : read (terminal false)=expand [2,8,20,32,38,34,24,10,4] := by decide +kernel
set_option maxRecDepth 24000 in
theorem short_odd : read (terminal true)=expand finalHistogram := by decide +kernel

theorem long_read (odd : Bool) (m : ℕ) : read (iteration odd (m+1))=expand finalHistogram :=
  (read_congr (fun _ hx => fixed odd m hx)).trans stable_read

end SixStripTransfer
