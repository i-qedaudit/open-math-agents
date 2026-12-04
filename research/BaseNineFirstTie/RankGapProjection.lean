import RankGapThreshold

/-! Recover the folded interior and maximum digit counts from positive gap thresholds. -/
namespace RankGapProjection
open KaprekarDigits LiftCore LiftBags RankGapThreshold

private theorem complement_count (B j : ℤ) (p : Word) :
    (p.reverse.map (fun d => B-d)).count j=p.count (B-j) := by
  have h := List.count_map_of_injective p.reverse (fun d : ℤ => B-d) (by intro a b e; change B-a=B-b at e; omega) (B-j)
  simpa only [sub_sub_cancel,List.count_reverse] using h

private theorem negative_absent {j : ℤ} (pos : 0<j) {p : Word} (hp : ∀ d∈p, 0<d) :
    j∉p.reverse.map (fun d => -d) := by
  intro h
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp h
  have := hp d (List.mem_reverse.mp hd)
  omega

private theorem positive_count {p w : Word} {z : ℕ} (form : Peel w p z) (hp : ∀ d∈p, 0<d)
    (j : ℤ) (pos : 0<j) : (diffs w).count j=p.count j := by
  rw [diffs_peel form,List.count_append,List.count_append,List.count_eq_zero.mpr (negative_absent pos hp)]
  simp [List.count_replicate,show (0:ℤ)≠j by omega]

private theorem number_positive {p w : Word} {z : ℕ} (form : Peel w p z) (hp : ∀ d∈p, 0<d) :
    above 1 (diffs w)=p.length := by
  have kept : p.countP (fun d => decide ((1:ℤ)≤d))=p.length := by
    apply List.countP_eq_length.mpr
    intro d hd
    simp only [decide_eq_true_eq]
    have := hp d hd
    omega
  have none : (p.reverse.map (fun d => -d)).countP (fun d => decide ((1:ℤ)≤d))=0 := by
    apply List.countP_eq_zero.mpr
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have := hp a (List.mem_reverse.mp ha)
    simp only [decide_eq_true_eq]
    omega
  rw [above,diffs_peel form]
  simp only [List.countP_append,List.countP_replicate,kept,none]
  simp

theorem interior {B : ℕ} (hb : 0<B) {w : Word} (ord : w.Pairwise (· ≤ ·)) (bd : bounded B w)
    {j : ℕ} (pos : 0<j) (lim : j<B) :
    (reduced B w).count (j:ℤ)=
      (above j (diffs w)-above ((j:ℤ)+1) (diffs w))+
      (above ((B:ℤ)-j) (diffs w)-above ((B:ℤ)-j+1) (diffs w)) := by
  obtain ⟨p,z,peel⟩ := peel_sorted w ord
  have bound := NineFixedCore.range_of_peel peel bd
  have hp : ∀ d∈p, 0<d := fun d hd => by have := (bound d hd).1; omega
  rw [reduced_peel (by exact_mod_cast hb) peel bd]
  simp only [List.count_append,complement_count,List.count_replicate]
  have unit : (B:ℤ)≠j := by omega
  have a := exact_count (diffs w) (j:ℤ)
  have b := exact_count (diffs w) ((B:ℤ)-j)
  rw [positive_count peel hp _ (by omega)] at a b
  simp [unit]
  omega

theorem top {B : ℕ} (hb : 0<B) {w : Word} (ord : w.Pairwise (· ≤ ·)) (bd : bounded B w) :
    (reduced B w).count (B:ℤ)=w.length-2*above 1 (diffs w) := by
  obtain ⟨p,z,peel⟩ := peel_sorted w ord
  have valid := NineFixedCore.range_of_peel peel bd
  have hp : ∀ d∈p, 0<d := fun d hd => by have := (valid d hd).1; omega
  have noTop : (B:ℤ)∉p := fun h => lt_irrefl _ (valid _ h).2
  have noZero : (0:ℤ)∉p := fun h => lt_irrefl _ (hp _ h)
  have len := peel.length_eq
  rw [reduced_peel (by exact_mod_cast hb) peel bd,number_positive peel hp]
  simp only [List.count_append,List.count_replicate_self,complement_count,sub_self,
    List.count_eq_zero.mpr noTop,List.count_eq_zero.mpr noZero]
  omega

theorem unit (w : Word) : (1:ℤ)∈diffs w ↔ above 2 (diffs w)<above 1 (diffs w) := by
  have h := exact_count (diffs w) 1
  have eq : (1:ℤ)+1=2 := by decide
  rw [eq] at h
  have mem : (1:ℤ)∈diffs w ↔ 0<(diffs w).count 1 := by simp
  rw [mem,h]
  omega

end RankGapProjection
