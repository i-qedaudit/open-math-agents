import SixZeroSeam

/-! Reflection, bounds and the exceptional width-six seam for the finite strip alphabet. -/
namespace SixStripReversal
open SixStripData SixTransferSeeds SixStripEndpoints SixColumnCoding SixZeroSeam

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem frames_nodup : frames.Nodup := by decide +kernel
theorem bands_nodup : bands.Nodup := by decide +kernel
theorem centers_nodup : centers.Nodup := by decide +kernel

theorem frame_mem {f : ℕ} : f ∈ frames ↔ f<1000 ∧ frameOK f=true := by
  rw [← frames_exact,List.mem_filter,List.mem_range]

theorem band_small : ∀ x ∈ bands, x<10000 := by decide +kernel

theorem band_mem {x : ℕ} : x ∈ bands ↔ x<10000 ∧ bandOK x=true :=
  ⟨fun h => ⟨band_small _ h,(bands_exact (band_small _ h)).2 h⟩,fun ⟨h,k⟩ => (bands_exact h).1 k⟩

theorem center_mem {x : ℕ} : x ∈ centers ↔ x ∈ bands ∧ reflect x=x := by
  rw [← centers_exact]
  simp only [List.mem_filter,beq_iff_eq]
  exact and_congr_right (fun _ => eq_comm)

theorem band_reflection : ∀ x ∈ bands, reflect x ∈ bands ∧ reflect (reflect x)=x ∧
    excess (reflect x)=excess x ∧ 6 ≤ borderDark x+dark (digit x 3) := by decide +kernel

theorem center_even : ∀ x ∈ centers, excess x%2=0 := by decide +kernel

theorem zero_test : ∀ f ∈ frames, zeroOK f=true ↔ central f=true ∧
    ∀ i : Fin 6, width (border f i)+width (border f (reverseRow i)) ≤ 3 := by decide +kernel

open SixStripBits SixStripSeams SixStripDrawing

theorem opposite_order {x y : ℕ} (h : ordered x y=true) : ordered (reflect y) (reflect x)=true := by
  obtain ⟨⟨i,px,py⟩,rows⟩ := (ordered_semantics x y).1 h
  apply (ordered_semantics ..).2
  constructor
  · refine ⟨reverseRow i,?_,?_⟩
    · change bit (reflect y) (reverseRow i) (3 : Fin 4)=true
      rw [reflect_bit,reverse_twice]
      exact py
    · change bit (reflect x) (reverseRow i) (0 : Fin 4)=true
      rw [reflect_bit,reverse_twice]
      exact px
  · intro j a b p q
    change bit (reflect y) j a=false at p
    change bit (reflect x) j b=false at q
    rw [reflect_bit] at p q
    have hle := rows (reverseRow j) (reversePos b) (reversePos a) q p
    change 3-(b:ℕ) ≤ 3-(a:ℕ) at hle
    have ha := a.isLt
    have hb := b.isLt
    change (a:ℕ) ≤ (b:ℕ)
    omega

end SixStripReversal
