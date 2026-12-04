import NineEvenBounds

/-! Distinct integer histogram keys for the bounded even-width census. -/
namespace NineEvenFrameKeys
open NineWidthCore NineCensusTable

def orbits := (List.range 34).flatMap cycles
def allRows := orbits.flatten
def heads := orbits.filterMap List.head?

private theorem indexed {M : ℕ} {l : List Row} {r : Row} (hm : M≤33) (hl : l∈cycles M) (hr : r∈l) :
    mass r=M := by
  have h := List.all_eq_true.mp (NineCensusRealization.well_indexed hm).2 l hl
  have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 r hr
  simpa using a

theorem in_catalogue {r : Row} : r∈allRows ↔ mass r≤33 ∧ listed r=true := by
  simp only [allRows,orbits,List.mem_flatten,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨l,⟨m,hm,hl⟩,hr⟩
    have size := indexed (by omega) hl hr
    refine ⟨by omega,List.any_eq_true.mpr ⟨l,?_,List.contains_iff_mem.mpr hr⟩⟩
    rwa [size]
  · rintro ⟨hm,h⟩
    obtain ⟨l,hl,hr⟩ := List.any_eq_true.mp h
    exact ⟨l,⟨mass r,by omega,hl⟩,List.contains_iff_mem.mp hr⟩

theorem heads_subset : heads⊆allRows := by
  intro r hr
  obtain ⟨l,hl,h⟩ := List.mem_filterMap.mp hr
  exact List.mem_flatten.mpr ⟨l,hl,List.mem_of_head? h⟩

def keys (group : List Row) : List (ℕ × Row) :=
  (List.range' 1 34).flatMap (fun s =>
    (group.filter (fun r => decide (mass r+s≤34))).map (fun r => (s,r)))

theorem member {group : List Row} {s : ℕ} {r : Row} :
    (s,r)∈keys group ↔ r∈group ∧ 0<s ∧ mass r+s≤34 := by
  simp only [keys,List.mem_flatMap,List.mem_range'_1,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,hs,_,⟨hr,hb⟩,eq⟩
    cases eq
    exact ⟨hr,by omega,hb⟩
  · rintro ⟨hr,hs,hb⟩
    exact ⟨s,⟨by omega,by omega⟩,r,⟨hr,hb⟩,rfl⟩

theorem unique_keys {group : List Row} (distinct : group.Nodup) : (keys group).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro s _
    exact (distinct.filter _).map (fun a b eq => congrArg Prod.snd eq)
  · have once : (List.range' 1 34).Nodup := by decide
    apply once.imp
    intro a b ne x ha hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,eq⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst eq).symm

set_option maxRecDepth 100000 in
theorem totals : allRows.Nodup ∧ heads.Nodup ∧ (keys allRows).length=821 ∧ (keys heads).length=178 := by
  decide +kernel

end NineEvenFrameKeys
