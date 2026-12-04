import DyadicFixedRank
import NineFixedCore

/-! Counting reverse-rank gaps by intersecting prefixes and reflected suffixes. -/
namespace RankGapThreshold
open LiftCore LiftBags DyadicFixedRank

def above (d : ℤ) (w : Word) := w.countP (fun z => decide (d≤z))

theorem decreasing {w : Word} (ord : w.Pairwise (· ≤ ·)) : (diffs w).Pairwise (· ≥ ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have ix : i<w.length := List.lt_length_right_of_zipWith hi
  have jx : j<w.length := List.lt_length_right_of_zipWith hj
  have low := List.pairwise_iff_getElem.mp ord i j ix jx lt
  have high := List.pairwise_iff_getElem.mp ord (w.length-1-j) (w.length-1-i) (by omega) (by omega) (by omega)
  simp only [diffs,List.getElem_zipWith,List.getElem_reverse]
  omega

theorem above_rank {w : Word} (ord : w.Pairwise (· ≥ ·)) (d : ℤ) {i : ℕ} (lt : i<w.length) :
    i<above d w ↔ d≤w[i] := by
  let z := w.map (fun x => -x)
  have inc : z.Pairwise (· ≤ ·) := List.pairwise_map.mpr (ord.imp (fun h => neg_le_neg h))
  have lim : i<z.length := by simpa [z] using lt
  have h := rank_iff inc (-d) lim
  have count : upto (-d) z=above d w := by simp [z,upto,above,List.countP_map,Function.comp_def]
  rw [count] at h
  simpa only [z,List.getElem_map,neg_le_neg_iff] using h

def coverage (B M : ℕ) (F : ℕ → ℕ) (d : ℕ) :=
  ((List.range (B-d)).map (fun k => min (F (k+1)) (M-F (k+d)))).foldr max 0

private theorem lt_maximum (i : ℕ) (l : List ℕ) :
    i<l.foldr max 0 ↔ ∃ k∈l, i<k := by
  induction l with
  | nil => simp
  | cons k l ih => simp [ih]

theorem lt_coverage {B M d i : ℕ} {F : ℕ → ℕ} :
    i<coverage B M F d ↔ ∃ k : ℕ, k<B-d ∧ i<F (k+1) ∧ i<M-F (k+d) := by
  simp only [coverage,lt_maximum,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨k,h,rfl⟩,v⟩
    exact ⟨k,h,lt_min_iff.mp v⟩
  · rintro ⟨k,h,a,b⟩
    exact ⟨_,⟨k,h,rfl⟩,lt_min a b⟩

theorem count {B : ℕ} {w : Word} (ord : w.Pairwise (· ≤ ·)) (bd : bounded B w) (d : ℕ) :
    above (d:ℤ) (diffs w)=coverage B w.length (fun a => upto (a:ℤ) w) d := by
  have len : (diffs w).length=w.length := by simp [diffs]
  have compare (i : ℕ) : i<above (d:ℤ) (diffs w) ↔ i<coverage B w.length (fun a => upto (a:ℤ) w) d := by
    rw [lt_coverage]
    by_cases inWord : i<w.length
    · have right : w.length-1-i<w.length := by omega
      rw [above_rank (decreasing ord) _ (by rwa [len])]
      simp only [diffs,List.getElem_zipWith,List.getElem_reverse]
      have low := bd _ (List.getElem_mem inWord)
      have high := bd _ (List.getElem_mem right)
      constructor
      · intro gap
        let k := (w[i]).toNat-1
        have lo : (k:ℤ)+1=w[i] := by dsimp [k]; omega
        have room : k<B-d := by omega
        refine ⟨k,room,(rank_iff ord _ inWord).2 (by push_cast; omega),?_⟩
        have rev : ¬w.length-1-i<upto (k+d:ℕ) w := by
          intro h
          have lim := (rank_iff ord _ right).1 h
          push_cast at lim
          omega
        omega
      · rintro ⟨k,_,left,rightCut⟩
        have lown := (rank_iff ord _ inWord).1 left
        have upper : ¬ w[w.length-1-i]≤(k+d:ℕ) := by
          intro le
          have lt := (rank_iff ord _ right).2 le
          omega
        push_cast at lown upper
        omega
    · have maxCount : above (d:ℤ) (diffs w)≤w.length := len ▸ List.countP_le_length
      constructor
      · omega
      · rintro ⟨k,_,le,_⟩
        have small : upto (k+1:ℕ) w≤w.length := List.countP_le_length
        omega
  have x := compare (above (d:ℤ) (diffs w))
  have y := compare (coverage B w.length (fun a => upto (a:ℤ) w) d)
  omega

theorem exact_count (w : Word) (d : ℤ) :
    above d w = w.count d+above (d+1) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [above,List.countP_cons,List.count_cons,decide_eq_true_eq,beq_iff_eq] at ih ⊢
    split_ifs <;> omega

end RankGapThreshold
