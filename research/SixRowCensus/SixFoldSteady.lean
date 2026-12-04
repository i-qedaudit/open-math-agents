import SixFoldOddSeed
import SixFoldEvenSeed
import SixFoldDistribution

/-! The same transfer graph also recovers the two constant-width-residue families. -/
namespace SixFoldSteady
open SixFoldStats SixFoldTrends SixFoldLayers SixFoldTable SixFoldDistribution SixFoldSymmetry FerlandBounds


set_option maxRecDepth 100000

def oddBase : Histogram := [2, 4, 8, 8, 8, 4, 2]

theorem odd_family (k : ℕ) : Distribution (21+4*k) (51+10*k) (12+3*k) k oddBase [] := by
  let v (r : ℕ) := start true (10+2*r)
  have step (r : ℕ) : Aligned (v r) (v (r+1)) (v (r+2)) := by
    have h := forever SixFoldOddSeed.seed (2*r) 0
    simpa only [v,start,level,show 10+2*(r+1)=10+2*r+2 by omega,show 10+2*(r+2)=10+2*r+4 by omega] using h
  have init : v 0=some (51,pad 12 oddBase) := by
    change entry (level true 10) 0=_
    rw [SixFoldOddLayers.level10]
    decide +kernel
  have next : v 1=some (61,pad 15 oddBase) := by
    change entry (level true 12) 0=_
    rw [SixFoldOddLayers.level12]
    decide +kernel
  have dim : width true (10+2*k)=21+4*k := by unfold width; simp; omega
  have best : IsGreatest (scores 6 (width true (10+2*k))) (51+10*k) := by
    rw [dim]
    have h := SixRowCrosswords.from_twenty_one (n:=21+4*k) (by omega)
    rwa [show 21+4*k+6*((21+4*k-1)/4)=51+10*k by omega] at h
  apply dim ▸ from_weight best (explicit_score v 51 step (by rw [init]; rfl) k)
  apply explicit v _ _ 12 step
  · funext j
    rw [init]
    exact coefficient_pad ..
  · funext j
    rw [next]
    simp only [weight,coefficient_pad,slide]
    simp [coefficient]

def evenBase : Histogram := [2, 8, 20, 32, 40, 36, 26, 12, 4]

theorem even_family (k : ℕ) : Distribution (30+4*k) (72+10*k) (18+3*k) k evenBase [] := by
  let v (r : ℕ) := start false (15+2*r)
  have step (r : ℕ) : Aligned (v r) (v (r+1)) (v (r+2)) := by
    have h := forever SixFoldEvenSeed.seed (2*r) 0
    simpa only [v,start,level,show 15+2*(r+1)=15+2*r+2 by omega,show 15+2*(r+2)=15+2*r+4 by omega] using h
  have init : v 0=some (72,pad 18 evenBase) := by
    change entry (level false 15) 0=_
    rw [SixFoldEvenLayers.level15]
    decide +kernel
  have next : v 1=some (82,pad 21 evenBase) := by
    change entry (level false 17) 0=_
    rw [SixFoldEvenLayers.level17]
    decide +kernel
  have dim : width false (15+2*k)=30+4*k := by unfold width; simp; omega
  have best : IsGreatest (scores 6 (width false (15+2*k))) (72+10*k) := by
    rw [dim]
    have h := SixRowCrosswords.from_twenty_one (n:=30+4*k) (by omega)
    rwa [show 30+4*k+6*((30+4*k-1)/4)=72+10*k by omega] at h
  apply dim ▸ from_weight best (explicit_score v 72 step (by rw [init]; rfl) k)
  apply explicit v _ _ 18 step
  · funext j
    rw [init]
    exact coefficient_pad ..
  · funext j
    rw [next]
    simp only [weight,coefficient_pad,slide]
    simp [coefficient]

end SixFoldSteady
