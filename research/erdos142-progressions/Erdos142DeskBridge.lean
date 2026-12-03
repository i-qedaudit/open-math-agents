import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2
import Erdos142ExtremalBridge

/-! # The exact desk proposition from the quantitative density theorem -/

namespace ProgressionRecognition
open Filter OAI.Erdos3
open scoped Topology

theorem desk_step_of_density (h : QuantitativeDensityTheorem) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2.H1 := by
  intro k hk
  exact polylogarithmic_colors_of_density (by omega) (h k (by omega)) 4

/-- The exact parent lower variant as stated in the original Formal Conjectures input. -/
theorem desk_lower_variant_of_density (h : QuantitativeDensityTheorem) :
    type_of% @Erdos142.erdos_142.variants.lower :=
  lower_variant_of_density h

end ProgressionRecognition

#print axioms ProgressionRecognition.desk_step_of_density
#print axioms ProgressionRecognition.desk_lower_variant_of_density
