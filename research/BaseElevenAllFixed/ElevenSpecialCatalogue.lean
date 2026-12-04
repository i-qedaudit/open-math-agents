import ElevenSpecialCasesA
import ElevenSpecialCasesB
import ElevenSpecialCasesC
import ElevenSpecialCasesD

/-! The finite certificates cover all pairs of exterior digits in base eleven. -/
namespace ElevenSpecialCatalogue
open KaprekarDigits KaprekarNatural NinePairs NestedKaprekarBands KaprekarFixedBalance
open KaprekarBoxCertificate ElevenFixedWeights ElevenSpecialBoxes

theorem checked (o : Edge) (mem : o ∈ intervals) : ∃ ts, bundle (keys o) ts=true := by
  obtain ⟨l,h⟩ := o
  obtain ⟨lo,lt,hi⟩ := (interval_mem _).mp mem
  change 0 ≤ l at lo
  change l < h at lt
  change h ≤ 10 at hi
  have cap : l ≤ 9 := by omega
  interval_cases l
  · exact ElevenSpecialCasesA.row0 h lt hi
  · exact ElevenSpecialCasesB.row1 h lt hi
  · exact ElevenSpecialCasesC.row2 h lt hi
  · exact ElevenSpecialCasesC.row3 h lt hi
  · exact ElevenSpecialCasesD.row4 h lt hi
  · exact ElevenSpecialCasesD.row5 h lt hi
  · exact ElevenSpecialCasesD.row6 h lt hi
  · exact ElevenSpecialCasesD.row7 h lt hi
  · exact ElevenSpecialCasesD.row8 h lt hi
  · exact ElevenSpecialCasesD.row9 h lt hi

theorem shapes {n : ℕ} (hn : 0 < n) (point : step 11 n=n) :
    ∃ (rs : List Band) (m : ℤ) (z : ℕ), copiesPositive rs ∧
      (edges rs,NestedKaprekarBands.midpoint m z) ∈ catalog ∧
      (digits 11 n).Perm (source m z rs) ∧
      ∀ f : ℤ → ℤ, totalLoss 10 f rs+(z:ℤ)*(f m-f 10)=correction 10 f (edges rs) := by
  obtain ⟨rs,m,z,ne,pos,ch,area,perm,bal⟩ := necessary (by decide : 2 ≤ 11) hn point
  have maxDigit : ((11:ℕ):ℤ)-1=10 := by decide
  rw [maxDigit] at area bal
  exact ⟨rs,m,z,pos,whole ne pos ch area bal checked,perm,bal⟩

end ElevenSpecialCatalogue
