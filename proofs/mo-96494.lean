import OMAStatements.S_mo_96494

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_96494.main := by
  intro P V _ _ rule graph charge
  classical
  simp [OMA.S_mo_96494.afterRule, sum_add_distrib, sum_sub_distrib, sum_comm]
