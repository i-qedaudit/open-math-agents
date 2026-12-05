import SkylineCheck

namespace SkylineBlocks
open OMA.S_oeis_a401614

def floors (v : Array ℕ) (i : Fin v.size) : ℕ := v[i.val]!

def rawChord (v : Array ℕ) (i j : ℕ) : Bool :=
  (List.range (j-i-1)).all fun a =>
    let k := i+1+a
    decide (v[k]!*(j-i) ≤ v[i]!*(j-k) + v[j]!*(k-i))

theorem rawChord_iff (v : Array ℕ) (i j : Fin v.size) :
    rawChord v i.val j.val = true ↔ Chord (floors v) i j := by
  simp only [rawChord,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro hall k hl hr
    have hl' := Fin.lt_def.mp hl
    have hr' := Fin.lt_def.mp hr
    have hh := hall (k.val-i.val-1) (by omega)
    have eqn : i.val+1+(k.val-i.val-1) = k.val := by omega
    simpa [floors,eqn] using hh
  · intro hh a ha
    have hj := j.isLt
    let k : Fin v.size := ⟨i.val+1+a,by omega⟩
    exact hh k (Fin.lt_def.mpr (by dsimp [k]; omega)) (Fin.lt_def.mpr (by dsimp [k]; omega))

def rawEdge (v : Array ℕ) (i j : ℕ) : Bool :=
  if i < j then rawChord v i j else if j < i then rawChord v j i else false

theorem rawEdge_eq (v : Array ℕ) (i j : Fin v.size) :
    rawEdge v i.val j.val = edge (floors v) i j := by
  rcases lt_trichotomy i j with hl | eqn | hr
  · have := Fin.lt_def.mp hl
    simp only [rawEdge,this,if_true,edge,hl]
    apply Bool.eq_iff_iff.mpr
    simp [rawChord_iff]
  · subst j; simp [rawEdge,edge]
  · have h₁ := Fin.lt_def.mp hr
    have h₂ := not_lt_of_gt hr
    have h₃ := not_lt_of_gt h₁
    simp only [rawEdge,h₃,if_false,h₁,if_true,edge,h₂,hr]
    apply Bool.eq_iff_iff.mpr
    simp [rawChord_iff]

def rawDegree (v : Array ℕ) (i : ℕ) : ℕ :=
  ((List.range v.size).filter fun j => rawEdge v i j).length

theorem rawDegree_eq (v : Array ℕ) (i : Fin v.size) :
    rawDegree v i.val = degree (floors v) i := by
  let s := (Finset.univ : Finset (Fin v.size)).filter (fun j => edge (floors v) i j = true)
  let t := (Finset.range v.size).filter (fun j => rawEdge v i.val j = true)
  have eqn : s.image Fin.val = t := by
    ext x
    simp only [Finset.mem_image,s,t,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j.isLt, (rawEdge_eq v i j).trans hj⟩
    · rintro ⟨hx,hh⟩
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      simpa only [← rawEdge_eq] using hh
  have card := Finset.card_image_of_injective s Fin.val_injective
  rw [eqn] at card
  have imageRange : (List.range v.size).toFinset = Finset.range v.size := by ext x; simp
  unfold rawDegree
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.toFinset_filter, imageRange]
  exact card

def rawChecked (v : Array ℕ) : Bool :=
  (List.range v.size).all fun i => decide (rawDegree v i = v[i]!)

theorem rawChecked_iff (v : Array ℕ) : rawChecked v = true ↔ Valid (floors v) := by
  simp only [rawChecked,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro hh i
    rw [← degree_agrees,← rawDegree_eq]
    exact hh i.val i.isLt
  · intro hv i hi
    let j : Fin v.size := ⟨i,hi⟩
    exact (rawDegree_eq v j).trans ((degree_agrees _ j).trans (hv j))

end SkylineBlocks
