import SixStripTransfer

/-! Initial histograms for zero or one separator band. -/
namespace SixTransferSeeds
open SixStripTransfer SixStripData SixWhiteColumns
set_option maxRecDepth 12000

def beginning (f i : ℕ) := ((List.range 3).filter fun j => !(col f j).testBit i).length
def zeroOK (f : ℕ) := overlap (col f 2) (columns[flip (digit f 2)]?.getD 0) &&
  (List.range 6).all (fun i => beginning f i+beginning f (5-i) ≤ 3)

def zeroValues := normalize ((frames.filter zeroOK).map borderDark)
def oneValues := normalize (frames.flatMap (fun f =>
  (centers.filter (starts f)).map (fun x => borderDark f+(excess x)/2)))

theorem zero_read : zeroValues=expand [1,2,5,10,10,8,6,4,2] := by decide +kernel
theorem one_read : oneValues=expand [2,4,10,16,18,18,14,8,4] := by decide +kernel

def weights : ℕ → List ℕ
  | 0 => zeroValues
  | 1 => oneValues
  | m+2 => read (iteration (m%2=1) (m/2))

theorem width_two : weights 2=expand [2,8,20,32,38,34,24,10,4] := short_even

theorem eventual {s : ℕ} (hs : 3 ≤ s) : weights s=expand finalHistogram := by
  obtain ⟨m,rfl⟩ : ∃ m, s=m+2 := ⟨s-2,by omega⟩
  by_cases small : m=1
  · subst m; exact short_odd
  · have n : m/2=(m/2-1)+1 := by omega
    change read (iteration _ (m/2))=_
    rw [n]
    exact long_read _ _

theorem six_total : (weights 0).length=48 := by rw [show weights 0=zeroValues by rfl,zero_read]; decide
theorem ten_total : (weights 1).length=94 := by rw [show weights 1=oneValues by rfl,one_read]; decide
theorem fourteen_total : (weights 2).length=172 := by rw [width_two]; decide
theorem long_total {s : ℕ} (hs : 3 ≤ s) : (weights s).length=180 := by rw [eventual hs]; decide

end SixTransferSeeds
