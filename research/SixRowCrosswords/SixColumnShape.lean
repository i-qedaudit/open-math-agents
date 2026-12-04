import FerlandBounds

/-! An occupied six-cell column has a single white interval. A black center cell forces a triple. -/
namespace SixColumnShape
open RectLines WeakLines Finset

theorem covering {w : Line} {n i : ℕ} (hi : i<n) (hw : w i=true) :
    ∃ s ∈ starts n w, s ≤ i ∧ ∀ j, s ≤ j → j ≤ i → w j=true := by
  induction i with
  | zero => exact ⟨0,mem_starts.mpr ⟨hi,hw,Or.inl rfl⟩,by omega,fun j _ up => by rwa [show j=0 by omega]⟩
  | succ i ih =>
    by_cases prev : w i=true
    · obtain ⟨s,hs,si,white⟩ := ih (by omega) prev
      refine ⟨s,hs,by omega,?_⟩
      intro j lo up
      rcases (show j ≤ i ∨ j=i+1 by omega) with early|rfl
      · exact white j lo early
      · exact hw
    · have black : w i=false := by simpa using prev
      refine ⟨i+1,mem_starts.mpr ⟨hi,hw,Or.inr (by simpa using black)⟩,by omega,?_⟩
      intro j lo up
      rwa [show j=i+1 by omega]

theorem convex {w : Line} (ok : Minimum 3 6 w) {i j k : ℕ} (hi : i<6) (hk : k<6)
    (whiteI : w i=true) (whiteK : w k=true) (lo : i ≤ j) (up : j ≤ k) : w j=true := by
  obtain ⟨s,hs,si,_⟩ := covering hi whiteI
  obtain ⟨t,ht,_,interval⟩ := covering hk whiteK
  have cap : (starts 6 w).card ≤ 1 := FerlandBounds.line_bound (t:=1) ok
  have eq := card_le_one.1 cap s hs t ht
  exact interval j (by omega) up

theorem bottom_triple {w : Line} (ok : Minimum 3 6 w) (live : ∃ i<6, w i=true)
    (missing : w 2=false) {i : ℕ} (hi : i<6) : w i=decide (3 ≤ i) := by
  have start_three (s : ℕ) (hs : s ∈ starts 6 w) : s=3 := by
    obtain ⟨fits,white⟩ := ok s hs
    by_contra ne
    have := white 2 (by omega) (by omega)
    simp [missing] at this
  by_cases bottom : 3 ≤ i
  · obtain ⟨j,hj,wj⟩ := live
    obtain ⟨s,hs,_,_⟩ := covering hj wj
    rw [decide_eq_true bottom]
    exact (ok s hs).2 i (by have := start_three s hs; omega) (by have := start_three s hs; omega)
  · rw [decide_eq_false bottom]
    by_contra! other
    have white : w i=true := by simpa using other
    obtain ⟨s,hs,lo,_⟩ := covering hi white
    have := start_three s hs
    omega

theorem top_triple {w : Line} (ok : Minimum 3 6 w) (live : ∃ i<6, w i=true)
    (missing : w 3=false) {i : ℕ} (hi : i<6) : w i=decide (i<3) := by
  have start_zero (s : ℕ) (hs : s ∈ starts 6 w) : s=0 := by
    obtain ⟨fits,white⟩ := ok s hs
    by_contra ne
    have := white 3 (by omega) (by omega)
    simp [missing] at this
  by_cases top : i<3
  · obtain ⟨j,hj,wj⟩ := live
    obtain ⟨s,hs,_,_⟩ := covering hj wj
    rw [decide_eq_true top]
    exact (ok s hs).2 i (by have := start_zero s hs; omega) (by have := start_zero s hs; omega)
  · rw [decide_eq_false top]
    by_contra! other
    have white : w i=true := by simpa using other
    obtain ⟨s,hs,_,through⟩ := covering hi white
    have := through 3 (by have := start_zero s hs; omega) (by omega)
    simp [missing] at this

end SixColumnShape
