import OddFrameData
import SixStripSeams

/-! Translate all packed strip tests to row inequalities and actual shared white cells. -/
namespace OddStripTests
open OddFrameData SixStripBits SixColumnCoding
open SixStripData (col)

def lo (x : ℕ) (i : Fin 6) := if !bit x i 0 then 0 else if !bit x i 1 then 1 else 2
def hi (x : ℕ) (i : Fin 6) := if !bit x i 2 then 2 else if !bit x i 1 then 1 else 0
def interval (v : Fin 3 → Bool) := ∃ a b : Fin 3, a ≤ b ∧ ∀ d, v d=false ↔ a ≤ d ∧ d ≤ b
instance (v : Fin 3 → Bool) : Decidable (interval v) := by unfold interval; infer_instance
instance (a b : ℕ) : Decidable (step a b) := by unfold step; infer_instance

theorem frame_mem {f : ℕ} : f ∈ frames ↔ f<100 ∧ frameOK f=true := by rw [←frames_exact,List.mem_filter,List.mem_range]
theorem band_mem {x : ℕ} : x ∈ bands ↔ x<1000 ∧ bandOK x=true := by rw [←bands_exact,List.mem_filter,List.mem_range]

set_option maxRecDepth 16000
set_option maxHeartbeats 0
theorem frame_test : ∀ f : Fin 100, frameOK f=true ↔ ∀ i : Fin 6, bit f i 0=true → bit f i 1=true := by decide +kernel
theorem band_test : ∀ x : Fin 1000, bandOK x=true ↔ step (col x 0) (col x 1) ∧ step (col x 1) (col x 2) ∧
    ∀ i : Fin 6, interval (fun d => bit x i d) := by decide +kernel

theorem frame_values : ∀ f ∈ frames, ∀ i : Fin 6, widthAt f i ≤ 2 ∧
    ∀ d : Fin 2, bit f i d=false ↔ (d:ℕ)<widthAt f i := by decide +kernel
theorem band_values : ∀ x ∈ bands, ∀ i : Fin 6, lo x i ≤ hi x i ∧ hi x i ≤ 2 ∧
    ∀ d : Fin 3, bit x i d=false ↔ lo x i ≤ d ∧ (d:ℕ) ≤ hi x i := by decide +kernel

theorem initial_test : ∀ f ∈ frames, ∀ x ∈ bands, starts f x=true ↔
    ∀ i : Fin 6, widthAt f i ≤ lo x i := by decide +kernel
theorem next_test : ∀ x ∈ bands, ∀ y ∈ bands, join x y=true ↔
    ∀ i : Fin 6, hi x i ≤ lo y i := by decide +kernel
theorem thin_test : ∀ f ∈ frames, thin f=true ↔
    ∀ i : Fin 6, widthAt f i+widthAt f (reverseRow i) ≤ 2 := by decide +kernel

def reverseThree (d : Fin 3) : Fin 3 := ⟨2-d,by omega⟩
theorem mirror_pixels : ∀ x ∈ bands, ∀ i : Fin 6, ∀ d : Fin 3,
    bit (mirror x) i d=bit x (reverseRow i) (reverseThree d) := by decide +kernel
theorem mirror_interval : ∀ x ∈ bands, ∀ i : Fin 6,
    lo (mirror x) (reverseRow i)=2-hi x i := by decide +kernel

theorem frame_equal (f g : Fin 100) : (∀ i : Fin 6, ∀ d : Fin 2, bit f i d=bit g i d) → f=g := by
  intro eq
  have each (d : Fin 2) : SixStripData.digit f d=SixStripData.digit g d :=
    by
      have h : mask ⟨SixStripData.digit f d,digit_lt ..⟩=mask ⟨SixStripData.digit g d,digit_lt ..⟩ := funext (fun i => eq i d)
      exact congrArg Fin.val (mask_injective h)
  have h0 := each 0
  have h1 := each 1
  change (f:ℕ)/1%10=(g:ℕ)/1%10 at h0
  change (f:ℕ)/10%10=(g:ℕ)/10%10 at h1
  have hf := f.isLt
  have hg := g.isLt
  apply Fin.ext
  omega

theorem band_equal {x y : ℕ} (hx : x ∈ bands) (hy : y ∈ bands)
    (pixels : ∀ i : Fin 6, ∀ d : Fin 3, bit x i d=bit y i d) : x=y := by
  have each (d : Fin 3) : SixStripData.digit x d=SixStripData.digit y d :=
    by
      have h : mask ⟨SixStripData.digit x d,digit_lt ..⟩=mask ⟨SixStripData.digit y d,digit_lt ..⟩ := funext (fun i => pixels i d)
      exact congrArg Fin.val (mask_injective h)
  have a : SixStripData.digit x 0=SixStripData.digit y 0 := each 0
  have b : SixStripData.digit x 1=SixStripData.digit y 1 := each 1
  have c : SixStripData.digit x 2=SixStripData.digit y 2 := each 2
  rw [←reconstruct3 (band_mem.1 hx).1,←reconstruct3 (band_mem.1 hy).1,a,b,c]

end OddStripTests
