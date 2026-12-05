import ArrayCheck

namespace SkylineBlocks
open OMA.S_oeis_a401614

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def v36 : Array ℕ := #[1, 3, 3, 2, 5, 2, 6, 2, 4, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 4, 2, 6, 2, 7, 2, 6, 2, 4, 3, 6, 2, 5, 2, 3, 3, 1]
def h36 : Fin 36 → ℕ := floors v36

theorem isValid36 : Valid h36 := by
  apply (rawChecked_iff v36).mp
  decide +kernel

theorem upper36 : a 36 ≤ 126 := by
  have eqn : Finset.univ.sum h36 = 126 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h36, isValid36, rfl⟩

def v37 : Array ℕ := #[1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 6, 2, 4, 4, 2, 8, 3, 3, 8, 2, 4, 3, 6, 2, 4, 2, 6, 2, 5, 2, 3, 3, 1]
def h37 : Fin 37 → ℕ := floors v37

theorem isValid37 : Valid h37 := by
  apply (rawChecked_iff v37).mp
  decide +kernel

theorem upper37 : a 37 ≤ 132 := by
  have eqn : Finset.univ.sum h37 = 132 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h37, isValid37, rfl⟩

def v38 : Array ℕ := #[1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 6, 2, 4, 4, 2, 8, 3, 3, 8, 2, 4, 3, 6, 2, 4, 2, 7, 2, 4, 2, 5, 2, 3, 1]
def h38 : Fin 38 → ℕ := floors v38

theorem isValid38 : Valid h38 := by
  apply (rawChecked_iff v38).mp
  decide +kernel

theorem upper38 : a 38 ≤ 136 := by
  have eqn : Finset.univ.sum h38 = 136 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h38, isValid38, rfl⟩

def v39 : Array ℕ := #[2, 2, 4, 2, 5, 3, 3, 6, 2, 4, 2, 7, 2, 4, 4, 2, 8, 2, 5, 2, 5, 2, 8, 2, 4, 4, 2, 7, 2, 4, 2, 6, 3, 3, 5, 2, 4, 2, 2]
def h39 : Fin 39 → ℕ := floors v39

theorem isValid39 : Valid h39 := by
  apply (rawChecked_iff v39).mp
  decide +kernel

theorem upper39 : a 39 ≤ 140 := by
  have eqn : Finset.univ.sum h39 = 140 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h39, isValid39, rfl⟩

def v40 : Array ℕ := #[1, 3, 3, 2, 5, 2, 6, 2, 4, 2, 6, 2, 4, 2, 7, 7, 2, 4, 2, 5, 5, 2, 4, 2, 7, 7, 2, 4, 2, 6, 2, 4, 2, 6, 2, 5, 2, 3, 3, 1]
def h40 : Fin 40 → ℕ := floors v40

theorem isValid40 : Valid h40 := by
  apply (rawChecked_iff v40).mp
  decide +kernel

theorem upper40 : a 40 ≤ 142 := by
  have eqn : Finset.univ.sum h40 = 142 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h40, isValid40, rfl⟩

def v41 : Array ℕ := #[1, 3, 3, 2, 5, 2, 6, 2, 4, 2, 6, 2, 4, 2, 7, 7, 2, 4, 2, 6, 2, 6, 2, 4, 2, 7, 7, 2, 4, 2, 6, 2, 4, 2, 6, 2, 5, 2, 3, 3, 1]
def h41 : Fin 41 → ℕ := floors v41

theorem isValid41 : Valid h41 := by
  apply (rawChecked_iff v41).mp
  decide +kernel

theorem upper41 : a 41 ≤ 146 := by
  have eqn : Finset.univ.sum h41 = 146 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h41, isValid41, rfl⟩

def v42 : Array ℕ := #[2, 2, 4, 2, 5, 2, 5, 2, 4, 2, 6, 6, 2, 4, 2, 5, 5, 2, 4, 2, 7, 7, 2, 4, 2, 5, 5, 2, 4, 2, 6, 6, 2, 4, 2, 5, 2, 5, 2, 4, 2, 2]
def h42 : Fin 42 → ℕ := floors v42

theorem isValid42 : Valid h42 := by
  apply (rawChecked_iff v42).mp
  decide +kernel

theorem upper42 : a 42 ≤ 150 := by
  have eqn : Finset.univ.sum h42 = 150 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h42, isValid42, rfl⟩

def v43 : Array ℕ := #[1, 3, 3, 2, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 3, 4, 2, 8, 2, 8, 2, 4, 3, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 2, 3, 3, 1]
def h43 : Fin 43 → ℕ := floors v43

theorem isValid43 : Valid h43 := by
  apply (rawChecked_iff v43).mp
  decide +kernel

theorem upper43 : a 43 ≤ 154 := by
  have eqn : Finset.univ.sum h43 = 154 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h43, isValid43, rfl⟩

def v44 : Array ℕ := #[1, 3, 3, 2, 5, 2, 6, 3, 4, 2, 6, 2, 7, 2, 4, 2, 6, 3, 4, 2, 8, 3, 3, 8, 2, 4, 3, 6, 2, 4, 2, 7, 2, 6, 2, 4, 3, 6, 2, 5, 2, 3, 3, 1]
def h44 : Fin 44 → ℕ := floors v44

theorem isValid44 : Valid h44 := by
  apply (rawChecked_iff v44).mp
  decide +kernel

theorem upper44 : a 44 ≤ 160 := by
  have eqn : Finset.univ.sum h44 = 160 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h44, isValid44, rfl⟩

def v45 : Array ℕ := #[1, 4, 2, 4, 2, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 3, 4, 2, 8, 2, 8, 2, 4, 3, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 2, 4, 2, 4, 1]
def h45 : Fin 45 → ℕ := floors v45

theorem isValid45 : Valid h45 := by
  apply (rawChecked_iff v45).mp
  decide +kernel

theorem upper45 : a 45 ≤ 162 := by
  have eqn : Finset.univ.sum h45 = 162 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h45, isValid45, rfl⟩

def v46 : Array ℕ := #[2, 2, 4, 2, 5, 2, 4, 2, 6, 2, 6, 2, 4, 3, 7, 2, 6, 2, 4, 4, 2, 8, 3, 3, 8, 2, 4, 4, 2, 6, 2, 7, 3, 4, 2, 6, 2, 6, 2, 4, 2, 5, 2, 4, 2, 2]
def h46 : Fin 46 → ℕ := floors v46

theorem isValid46 : Valid h46 := by
  apply (rawChecked_iff v46).mp
  decide +kernel

theorem upper46 : a 46 ≤ 168 := by
  have eqn : Finset.univ.sum h46 = 168 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h46, isValid46, rfl⟩

def v47 : Array ℕ := #[1, 3, 2, 5, 3, 3, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 3, 4, 2, 8, 2, 8, 2, 4, 3, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 3, 3, 5, 2, 3, 1]
def h47 : Fin 47 → ℕ := floors v47

theorem isValid47 : Valid h47 := by
  apply (rawChecked_iff v47).mp
  decide +kernel

theorem upper47 : a 47 ≤ 170 := by
  have eqn : Finset.univ.sum h47 = 170 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h47, isValid47, rfl⟩

def v48 : Array ℕ := #[1, 3, 3, 2, 5, 2, 6, 3, 4, 2, 6, 2, 7, 2, 4, 2, 7, 2, 5, 2, 5, 2, 8, 3, 3, 8, 2, 5, 2, 5, 2, 7, 2, 4, 2, 7, 2, 6, 2, 4, 3, 6, 2, 5, 2, 3, 3, 1]
def h48 : Fin 48 → ℕ := floors v48

theorem isValid48 : Valid h48 := by
  apply (rawChecked_iff v48).mp
  decide +kernel

theorem upper48 : a 48 ≤ 176 := by
  have eqn : Finset.univ.sum h48 = 176 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h48, isValid48, rfl⟩

def v49 : Array ℕ := #[2, 2, 4, 2, 5, 3, 3, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 3, 4, 2, 8, 2, 8, 2, 4, 3, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 3, 3, 5, 2, 4, 2, 2]
def h49 : Fin 49 → ℕ := floors v49

theorem isValid49 : Valid h49 := by
  apply (rawChecked_iff v49).mp
  decide +kernel

theorem upper49 : a 49 ≤ 178 := by
  have eqn : Finset.univ.sum h49 = 178 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h49, isValid49, rfl⟩

def v50 : Array ℕ := #[1, 3, 3, 2, 5, 2, 6, 3, 4, 2, 6, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 3, 3, 8, 3, 3, 8, 3, 3, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 6, 2, 4, 3, 6, 2, 5, 2, 3, 3, 1]
def h50 : Fin 50 → ℕ := floors v50

theorem isValid50 : Valid h50 := by
  apply (rawChecked_iff v50).mp
  decide +kernel

theorem upper50 : a 50 ≤ 184 := by
  have eqn : Finset.univ.sum h50 = 184 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h50, isValid50, rfl⟩

def v51 : Array ℕ := #[1, 3, 3, 2, 5, 2, 6, 3, 4, 2, 6, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 3, 4, 2, 8, 2, 8, 2, 4, 3, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 6, 2, 4, 3, 6, 2, 5, 2, 3, 3, 1]
def h51 : Fin 51 → ℕ := floors v51

theorem isValid51 : Valid h51 := by
  apply (rawChecked_iff v51).mp
  decide +kernel

theorem upper51 : a 51 ≤ 186 := by
  have eqn : Finset.univ.sum h51 = 186 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h51, isValid51, rfl⟩

def v52 : Array ℕ := #[2, 3, 2, 5, 2, 6, 2, 4, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 2, 6, 2, 6, 3, 4, 2, 8, 8, 2, 4, 3, 6, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 2, 6, 2, 4, 2, 6, 2, 5, 2, 3, 2]
def h52 : Fin 52 → ℕ := floors v52

theorem isValid52 : Valid h52 := by
  apply (rawChecked_iff v52).mp
  decide +kernel

theorem upper52 : a 52 ≤ 194 := by
  have eqn : Finset.univ.sum h52 = 194 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h52, isValid52, rfl⟩

def v53 : Array ℕ := #[1, 3, 3, 2, 5, 2, 6, 3, 4, 2, 6, 2, 7, 2, 6, 2, 4, 3, 7, 2, 6, 2, 4, 4, 2, 8, 2, 8, 2, 4, 4, 2, 6, 2, 7, 3, 4, 2, 6, 2, 7, 2, 6, 2, 4, 3, 6, 2, 5, 2, 3, 3, 1]
def h53 : Fin 53 → ℕ := floors v53

theorem isValid53 : Valid h53 := by
  apply (rawChecked_iff v53).mp
  decide +kernel

theorem upper53 : a 53 ≤ 198 := by
  have eqn : Finset.univ.sum h53 = 198 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h53, isValid53, rfl⟩

def v54 : Array ℕ := #[1, 3, 3, 2, 5, 2, 6, 2, 4, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 2, 6, 2, 6, 3, 4, 2, 8, 8, 2, 4, 3, 6, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 2, 6, 2, 4, 2, 6, 2, 5, 2, 3, 3, 1]
def h54 : Fin 54 → ℕ := floors v54

theorem isValid54 : Valid h54 := by
  apply (rawChecked_iff v54).mp
  decide +kernel

theorem upper54 : a 54 ≤ 198 := by
  have eqn : Finset.univ.sum h54 = 198 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h54, isValid54, rfl⟩

def v55 : Array ℕ := #[1, 3, 3, 2, 5, 2, 6, 2, 4, 2, 6, 2, 4, 2, 7, 7, 2, 4, 4, 2, 6, 2, 7, 3, 4, 2, 8, 2, 8, 2, 4, 3, 7, 2, 6, 2, 4, 4, 2, 7, 7, 2, 4, 2, 6, 2, 4, 2, 6, 2, 5, 2, 3, 3, 1]
def h55 : Fin 55 → ℕ := floors v55

theorem isValid55 : Valid h55 := by
  apply (rawChecked_iff v55).mp
  decide +kernel

theorem upper55 : a 55 ≤ 206 := by
  have eqn : Finset.univ.sum h55 = 206 := by decide +kernel
  rw [← eqn]
  apply Nat.sInf_le
  exact ⟨h55, isValid55, rfl⟩

end SkylineBlocks
