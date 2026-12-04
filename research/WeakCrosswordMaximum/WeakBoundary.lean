import WeakCapacity

/-! At equality the two outer three-cell strips expose at least two nonmaximal columns. -/
namespace WeakBoundary
open Finset WeakLines WeakCapacity

def nearEnd (n i : ℕ) : Prop := i < n ∧ (i < 3 ∨ n ≤ i+3)

theorem exterior_room {m : ℕ} {w : Line} {C : Finset ℕ} (hm : 1 ≤ m)
    (sub : C ⊆ ordinary m) (black : ∀ i ∈ C, w i=false) :
    C.card + (exteriorWhites m w).card ≤ 3*m := by
  have dis : Disjoint C (exteriorWhites m w) := by
    apply disjoint_left.mpr
    intro i hi hw
    have eq := (mem_filter.mp hw).2
    simp [black i hi] at eq
  rw [← card_union_of_disjoint dis,← ordinary_card hm]
  exact card_le_card (union_subset sub (filter_subset ..))

theorem tight_blacks {m : ℕ} {w : Line} {C : Finset ℕ} (hm : 4 ≤ m)
    (full : Three (size m) w) (one : deficit m w=1) (many : C.card=m+2)
    (sub : C ⊆ blacks (size m) w) : C = blacks (size m) w := by
  have white := white_capacity full
  have total := color_partition (size m) w
  have dim : size m=4*m-1 := rfl
  unfold deficit at one
  exact eq_of_subset_of_card_le sub (by omega)

theorem near_ordinary {m i : ℕ} (hm : 4 ≤ m) (near : nearEnd (size m) i) : i ∈ ordinary m := by
  apply mem_ordinary.mpr
  obtain ⟨hi,l|r⟩ := near <;> have dim : size m=4*m-1 := rfl <;> exact ⟨hi,by omega⟩

theorem white_ends {n i : ℕ} {w : Line} (hn : 3≤n) (full : Three n w)
    (left : w 0=true) (right : w (n-1)=true) (near : nearEnd n i) : w i=true := by
  have start : 0 ∈ starts n w := mem_starts.mpr ⟨by omega,left,Or.inl rfl⟩
  obtain ⟨hi,l|r⟩ := near
  · exact (full _ start).2 i (by omega) (by omega)
  · have back (a : ℕ) (ha : a<n) (edge : n≤a+2) (wa : w a=true) : w (a-1)=true := by
      cases p : w (a-1) with
      | true => rfl
      | false =>
        have h : a ∈ starts n w := mem_starts.mpr ⟨ha,wa,Or.inr p⟩
        have tooLong := (full _ h).1
        omega
    have second := back (n-1) (by omega) (by omega) right
    rw [show n-1-1=n-2 by omega] at second
    have third := back (n-2) (by omega) (by omega) second
    have e : i=n-1 ∨ i=n-2 ∨ i=n-2-1 := by omega
    rcases e with rfl|rfl|rfl <;> assumption

theorem boundary_pattern {m : ℕ} {w : Line} {C : Finset ℕ} (hm : 4 ≤ m)
    (full : Three (size m) w) (one : deficit m w = 1) (many : C.card=m+2)
    (out : C ⊆ ordinary m) (black : ∀ i ∈ C, w i=false) :
    w 0=false ∧ w (size m-1)=false ∧
    ∃ a b, a<b ∧ nearEnd (size m) a ∧ nearEnd (size m) b ∧ w a=true ∧ w b=true := by
  let n := size m
  have dim : n=4*m-1 := rfl
  have runs : count n w=m-1 := by unfold deficit at one; change m-count n w=1 at one; omega
  have Csub : C ⊆ blacks n w := fun i hi =>
    mem_filter.mpr ⟨mem_range.mpr (mem_ordinary.mp (out hi)).1,black i hi⟩
  have Ceq := tight_blacks hm full one many Csub
  have color := color_partition n w
  have whiteSize : (whites n w).card=3*count n w := by rw [← Ceq] at color; omega
  have cover : (starts n w).biUnion triple = whites n w :=
    eq_of_subset_of_card_le (triples_white full) (by rw [triples_size full,whiteSize])
  have eroom := exterior_room (by omega : 1 ≤ m) out black
  have phase : ∀ s ∈ starts n w, s%4≠0 :=
    fun _ hs => tight_phase full (by change (exteriorWhites m w).card ≤ 2*count n w; omega) hs
  have ends (i : ℕ) (hi : i<n) (edge : i=0 ∨ i=n-1) : w i=false := by
    cases eq : w i with
    | false => rfl
    | true =>
      have hit : i ∈ whites n w := mem_filter.mpr ⟨mem_range.mpr hi,eq⟩
      rw [←cover] at hit
      obtain ⟨s,hs,mem⟩ := mem_biUnion.mp hit
      obtain ⟨lo,up⟩ := mem_Icc.mp mem
      have diff := phase _ hs
      have fit : s+2<n := (full _ hs).1
      omega
  refine ⟨ends 0 (by omega) (Or.inl rfl),ends (n-1) (by omega) (Or.inr rfl),?_⟩
  obtain ⟨f,pos⟩ := positions full
  obtain ⟨first,_,_⟩ := pos 0 (by change 0<count n w; omega)
  obtain ⟨last,dist,_⟩ := pos (m-2) (by change m-2<count n w; omega)
  have firstPhase := phase _ first
  have lastPhase := phase _ last
  have tail : f (m-2)+2<n := (full _ last).1
  have firstWhite := (full _ first).2
  have lastWhite := (full _ last).2
  change ∃ a b, a<b ∧ nearEnd n a ∧ nearEnd n b ∧ w a=true ∧ w b=true
  have loc : f 0=1 ∨ f 0=2 ∨ f 0=3 := by omega
  rcases loc with low|low|low
  · exact ⟨1,2,by omega,⟨by omega,Or.inl (by omega)⟩,⟨by omega,Or.inl (by omega)⟩,
      firstWhite _ (by omega) (by omega),firstWhite _ (by omega) (by omega)⟩
  · exact ⟨2,n-3,by omega,⟨by omega,Or.inl (by omega)⟩,⟨by omega,Or.inr (by omega)⟩,
      firstWhite _ (by omega) (by omega),lastWhite _ (by omega) (by omega)⟩
  · exact ⟨n-3,n-2,by omega,⟨by omega,Or.inr (by omega)⟩,⟨by omega,Or.inr (by omega)⟩,
      lastWhite _ (by omega) (by omega),lastWhite _ (by omega) (by omega)⟩

end WeakBoundary
