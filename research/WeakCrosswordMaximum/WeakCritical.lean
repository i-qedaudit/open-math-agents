import WeakCharges

/-! Two boundary columns together spend more than the single remaining deficit. -/
namespace WeakCritical
open Finset WeakLines WeakCapacity WeakBoundary WeakGrid WeakSurplus WeakCharges

def faulty (m : ℕ) (g : Board) : Finset ℕ :=
  (special m).filter (fun i => 2 ≤ deficit m (g i))

theorem faulty_count (m : ℕ) (g : Board) : (faulty m g).card ≤ extraTotal m g 0 := by
  have sub : faulty m g ⊆ range (size m) :=
    fun _ hi => mem_range.mpr (mem_special.mp (mem_filter.mp hi).1).1
  have point (i : ℕ) (hi : i ∈ faulty m g) : 1 ≤ extraAt m g 0 i := by
    have bound := (mem_filter.mp hi).2
    unfold extraAt base
    by_cases mx : i ∈ maxima m g <;> simp only [mx,ite_true,ite_false,ite_self,Nat.add_zero] <;> omega
  have a := sum_le_sum point
  have b := sum_le_sum_of_subset (f:=extraAt m g 0) sub
  simpa [extraTotal] using a.trans b

theorem clean_exists {m : ℕ} {g : Board} (hm : 4 ≤ m) (h : Legal (size m) g)
    (rows : maxima m g ⊆ ordinary m) (few : (faulty m g).card ≤ 1) :
    ∃ r ∈ special m, deficit m (g r)=1 := by
  by_contra! none
  have sub : special m ⊆ faulty m g := by
    intro i hi
    have d := positive_deficit h (mem_special.mp hi).1 (special_nonmax rows hi)
    have ne := none i hi
    exact mem_filter.mpr ⟨hi,by omega⟩
  have bound := card_le_card sub
  rw [special_card (by omega)] at bound
  omega

theorem boundary_excess {m j f : ℕ} {g : Board} (hm : 4 ≤ m) (h : Legal (size m) g)
    (rows : maxima m g ⊆ ordinary m) (many : (maxima m (transpose g)).card=m+2)
    (left : 0 ∈ maxima m (transpose g)) (right : size m-1 ∈ maxima m (transpose g))
    (jNear : nearEnd (size m) j) (jMiss : j ∉ maxima m (transpose g)) (few : (faulty m g).card ≤ 1) :
    1 ≤ extraAt m (transpose g) f j := by
  have dim : size m=4*m-1 := rfl
  have sub : blacks (size m) (transpose g j) ⊆ faulty m g := by
    intro r hr
    obtain ⟨rn,bk⟩ := mem_filter.mp hr
    have ri := mem_range.mp rn
    change g r j=false at bk
    by_cases sp : r ∈ special m
    · refine mem_filter.mpr ⟨sp,?_⟩
      have d := positive_deficit h ri (special_nonmax rows sp)
      by_contra! small
      have eq := tight_blacks hm (h.1 r ri) (by omega) many (forced_subset h sp)
      apply jMiss
      rw [eq]
      exact mem_filter.mpr ⟨mem_range.mpr jNear.1,bk⟩
    · have outside : r%4≠3 := fun eq => sp (mem_special.mpr ⟨ri,eq⟩)
      have first := max_entry (legal_transpose h) left ri
      have last := max_entry (legal_transpose h) right ri
      have White : g r j=true := white_ends (by omega) (h.1 r ri)
        (by simpa [transpose,outside] using first) (by simpa [transpose,outside] using last) jNear
      simp [bk] at White
  have lim := (card_le_card sub).trans few
  have countLim := clue_bound (size m) (transpose g j)
  have amount := ordinary_base (g:=transpose g) (f:=f) hm (near_ordinary hm jNear) jMiss
  unfold extraAt
  rw [amount]
  unfold deficit
  omega

theorem critical {m f : ℕ} {g : Board} (hm : 4 ≤ m) (h : Legal (size m) g)
    (rows : maxima m g ⊆ ordinary m) (cols : maxima m (transpose g) ⊆ ordinary m)
    (many : (maxima m (transpose g)).card=m+2) :
    2 ≤ extraTotal m g 0 + extraTotal m (transpose g) f := by
  by_contra! small
  have few := faulty_count m g
  have sparse : (faulty m g).card ≤ 1 := by omega
  obtain ⟨r,hr,one⟩ := clean_exists hm h rows sparse
  have valid := h.1 r (mem_special.mp hr).1
  have eq := tight_blacks hm valid one many (forced_subset h hr)
  obtain ⟨blackLeft,blackRight,a,b,lt,an,bn,aw,bw⟩ :=
    boundary_pattern (w:=g r) hm valid one many cols (fun c hc => forced_black h hr hc)
  have dim : size m=4*m-1 := rfl
  have left : 0 ∈ maxima m (transpose g) := by rw [eq]; exact mem_filter.mpr ⟨mem_range.mpr (by omega),blackLeft⟩
  have right : size m-1 ∈ maxima m (transpose g) := by rw [eq]; exact mem_filter.mpr ⟨mem_range.mpr (by omega),blackRight⟩
  have missing (j : ℕ) (white : g r j=true) : j ∉ maxima m (transpose g) := by
    intro jh
    have b := forced_black h hr jh
    simp [b] at white
  have aa := boundary_excess (f:=f) hm h rows many left right an (missing _ aw) sparse
  have bb := boundary_excess (f:=f) hm h rows many left right bn (missing _ bw) sparse
  have excess := two_extras an.1 bn.1 lt aa bb
  omega

end WeakCritical
