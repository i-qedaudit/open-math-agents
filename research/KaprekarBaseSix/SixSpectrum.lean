import SixCatalogue

namespace SixDynamics
open SixCertificate
def advance (s : Option State) : Option State := s.bind next
def Returns (k : ℕ) (s : State) : Prop := advance^[k] (some s)=some s
def Short (s : State) : Prop := Returns 2 s ∨ Returns 3 s ∨ Returns 6 s ∨ Returns 7 s
instance (s : State) : Decidable (Short s) := by unfold Short Returns; infer_instance
theorem special_returns : ∀ s∈special, Short s := by decide +kernel

private theorem guard0_0 : ((families (0,0))[0]?.getD []) = [vars.q.shift (-1),vars.z.sub vars.q,((vars.x.sub vars.z).plus vars.q).shift (-1),((vars.y.sub vars.z).plus vars.q).shift (-1)] := rfl
private theorem target0_0 : ((targets (0,0))[0]?.getD ((0,0),vars)) = ((0,0),⟨vars.q,vars.y,vars.x,vars.z⟩) := rfl
private theorem guard0_1 : ((families (0,0))[1]?.getD []) = eqs vars.q ++ eqs (vars.y.sub vars.z) ++ [vars.z.shift (-1),vars.y.sub vars.x] := rfl
private theorem target0_1 : ((targets (0,0))[1]?.getD ((0,0),vars)) = ((0,0),vars) := rfl
private theorem guard1_0 : ((families (2,-1))[0]?.getD []) = eqs (vars.q.shift (-1)) ++ eqs vars.z ++ [vars.y.shift (-2)] := rfl
private theorem target1_0 : ((targets (2,-1))[0]?.getD ((2,-1),vars)) = ((2,-1),⟨Row.cn 1,vars.y.shift (-2),vars.x.shift 2,Row.cn 0⟩) := rfl
private theorem guard1_1 : ((families (2,-1))[1]?.getD []) = eqs (vars.q.shift (-1)) ++ eqs (vars.z.shift (-1)) ++ eqs (vars.y.shift (-1)) ++ [vars.x.shift (-1)] := rfl
private theorem target1_1 : ((targets (2,-1))[1]?.getD ((2,-1),vars)) = ((-2,1),⟨Row.cn 0,Row.cn 2,vars.x,Row.cn 2⟩) := rfl
private theorem guard5_0 : ((families (-2,1))[0]?.getD []) = eqs vars.q ++ eqs (vars.z.shift (-2)) ++ eqs (vars.x.shift (-2)) ++ [vars.y.shift (-1)] := rfl
private theorem target5_0 : ((targets (-2,1))[0]?.getD ((-2,1),vars)) = ((2,-1),⟨Row.cn 1,vars.y,Row.cn 1,Row.cn 1⟩) := rfl
private theorem twice0_0 (p : Point) (hp : Holds p initialRows) (h : Holds p ((families (0,0))[0]?.getD [])) : Returns 2 ((0,0),p) := by
  obtain ⟨q,x,y,z⟩ := p
  let b : Point := ⟨q,y,x,z⟩
  have first := (SixLocal0.rule0 _ hp h).1
  rw [target0_0] at first
  have hf : next ((0,0),⟨q,x,y,z⟩) = some ((0,0),b) := by simpa [b,Frame.atPoint] using first
  rw [guard0_0] at h
  simp [Holds] at h
  have raw := hp
  simp [Holds,initialRows] at raw
  have pb : Holds b initialRows := by
    simp [Holds,initialRows,b] at hp ⊢
    omega
  have gb : Holds b ((families (0,0))[0]?.getD []) := by
    rw [guard0_0]
    simp [Holds,b]
    omega
  have second := (SixLocal0.rule0 _ pb gb).1
  rw [target0_0] at second
  have hs : next ((0,0),b)=some ((0,0),⟨q,x,y,z⟩) := by
    simpa [b,Frame.atPoint] using second
  change ((next _).bind next) = _
  rw [hf]
  exact hs

private theorem twice0_1 (p : Point) (hp : Holds p initialRows) (h : Holds p ((families (0,0))[1]?.getD [])) : Returns 2 ((0,0),p) := by
  obtain ⟨q,x,y,z⟩ := p
  let b : Point := ⟨q,x,y,z⟩
  have first := (SixLocal0.rule1 _ hp h).1
  rw [target0_1] at first
  have hf : next ((0,0),⟨q,x,y,z⟩) = some ((0,0),b) := by simpa [b,Frame.atPoint] using first
  rw [guard0_1] at h
  simp [Holds,eqs] at h
  have raw := hp
  simp [Holds,initialRows] at raw
  have pb : Holds b initialRows := by
    simp [Holds,initialRows,b] at hp ⊢
    omega
  have gb : Holds b ((families (0,0))[1]?.getD []) := by
    rw [guard0_1]
    simp [Holds,eqs,b]
    omega
  have second := (SixLocal0.rule1 _ pb gb).1
  rw [target0_1] at second
  have hs : next ((0,0),b)=some ((0,0),⟨q,x,y,z⟩) := by
    simpa [b,Frame.atPoint] using second
  change ((next _).bind next) = _
  rw [hf]
  exact hs

private theorem twice1_0 (p : Point) (hp : Holds p initialRows) (h : Holds p ((families (2,-1))[0]?.getD [])) : Returns 2 ((2,-1),p) := by
  obtain ⟨q,x,y,z⟩ := p
  let b : Point := ⟨1,y+(-2),x+2,0⟩
  have first := (SixLocal1.rule0 _ hp h).1
  rw [target1_0] at first
  have hf : next ((2,-1),⟨q,x,y,z⟩) = some ((2,-1),b) := by simpa [b,Frame.atPoint] using first
  rw [guard1_0] at h
  simp [Holds,eqs] at h
  have raw := hp
  simp [Holds,initialRows] at raw
  have pb : Holds b initialRows := by
    simp [Holds,initialRows,b] at hp ⊢
    omega
  have gb : Holds b ((families (2,-1))[0]?.getD []) := by
    rw [guard1_0]
    simp [Holds,eqs,b]
    omega
  have second := (SixLocal1.rule0 _ pb gb).1
  rw [target1_0] at second
  have qq : q=1 := by omega
  have zz : z=0 := by omega
  have hs : next ((2,-1),b)=some ((2,-1),⟨q,x,y,z⟩) := by
    simpa [b,Frame.atPoint,qq,zz] using second
  change ((next _).bind next) = _
  rw [hf]
  exact hs

private theorem twice1_1 (p : Point) (hp : Holds p initialRows) (h : Holds p ((families (2,-1))[1]?.getD [])) : Returns 2 ((2,-1),p) := by
  obtain ⟨q,x,y,z⟩ := p
  let b : Point := ⟨0,2,x,2⟩
  have first := (SixLocal1.rule1 _ hp h).1
  rw [target1_1] at first
  have hf : next ((2,-1),⟨q,x,y,z⟩) = some ((-2,1),b) := by simpa [b,Frame.atPoint] using first
  rw [guard1_1] at h
  simp [Holds,eqs] at h
  have raw := hp
  simp [Holds,initialRows] at raw
  have pb : Holds b initialRows := by
    simp [Holds,initialRows,b] at hp ⊢
    omega
  have gb : Holds b ((families (-2,1))[0]?.getD []) := by
    rw [guard5_0]
    simp [Holds,eqs,b]
    omega
  have second := (SixLocal5.rule0 _ pb gb).1
  rw [target5_0] at second
  have qq : q=1 := by omega
  have yy : y=1 := by omega
  have zz : z=1 := by omega
  have hs : next ((-2,1),b)=some ((2,-1),⟨q,x,y,z⟩) := by
    simpa [b,Frame.atPoint,qq,yy,zz] using second
  change ((next _).bind next) = _
  rw [hf]
  exact hs

private theorem twice5_0 (p : Point) (hp : Holds p initialRows) (h : Holds p ((families (-2,1))[0]?.getD [])) : Returns 2 ((-2,1),p) := by
  obtain ⟨q,x,y,z⟩ := p
  let b : Point := ⟨1,y,1,1⟩
  have first := (SixLocal5.rule0 _ hp h).1
  rw [target5_0] at first
  have hf : next ((-2,1),⟨q,x,y,z⟩) = some ((2,-1),b) := by simpa [b,Frame.atPoint] using first
  rw [guard5_0] at h
  simp [Holds,eqs] at h
  have raw := hp
  simp [Holds,initialRows] at raw
  have pb : Holds b initialRows := by
    simp [Holds,initialRows,b] at hp ⊢
    omega
  have gb : Holds b ((families (2,-1))[1]?.getD []) := by
    rw [guard1_1]
    simp [Holds,eqs,b]
    omega
  have second := (SixLocal1.rule1 _ pb gb).1
  rw [target1_1] at second
  have qq : q=0 := by omega
  have xx : x=2 := by omega
  have zz : z=2 := by omega
  have hs : next ((2,-1),b)=some ((-2,1),⟨q,x,y,z⟩) := by
    simpa [b,Frame.atPoint,qq,xx,zz] using second
  change ((next _).bind next) = _
  rw [hf]
  exact hs

private theorem identifies (p t : Point)
    (h : Holds p (eqs (vars.q.shift (-t.q)) ++ eqs (vars.x.shift (-t.x)) ++
         eqs (vars.y.shift (-t.y)) ++ eqs (vars.z.shift (-t.z)))) : p=t := by
  rcases p with ⟨q,x,y,z⟩
  rcases t with ⟨r,s,u,v⟩
  simp [Holds,eqs] at h
  congr 1 <;> omega

theorem listed_short (s : State) (m : s.1∈offsets) (v : Valid s) (h : Listed s) : Short s := by
  obtain ⟨d,p⟩ := s
  have hp := coordinates_of_valid v
  change d∈offsets at m
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨g,hm,hy⟩ := h
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hm
    change i<10 at hi
    subst g
    interval_cases i
    · exact Or.inl (twice0_0 p hp hy)
    · exact Or.inl (twice0_1 p hp hy)
    · have ht : p=⟨1,0,0,1⟩ := identifies p ⟨1,0,0,1⟩ hy
      subst p
      exact special_returns ((0,0),⟨1,0,0,1⟩) (by decide)
    · have ht : p=⟨0,1,0,0⟩ := identifies p ⟨0,1,0,0⟩ hy
      subst p
      exact special_returns ((0,0),⟨0,1,0,0⟩) (by decide)
    · have ht : p=⟨0,0,1,0⟩ := identifies p ⟨0,0,1,0⟩ hy
      subst p
      exact special_returns ((0,0),⟨0,0,1,0⟩) (by decide)
    · have ht : p=⟨0,1,0,2⟩ := identifies p ⟨0,1,0,2⟩ hy
      subst p
      exact special_returns ((0,0),⟨0,1,0,2⟩) (by decide)
    · have ht : p=⟨0,1,1,0⟩ := identifies p ⟨0,1,1,0⟩ hy
      subst p
      exact special_returns ((0,0),⟨0,1,1,0⟩) (by decide)
    · have ht : p=⟨0,0,1,2⟩ := identifies p ⟨0,0,1,2⟩ hy
      subst p
      exact special_returns ((0,0),⟨0,0,1,2⟩) (by decide)
    · have ht : p=⟨0,0,1,3⟩ := identifies p ⟨0,0,1,3⟩ hy
      subst p
      exact special_returns ((0,0),⟨0,0,1,3⟩) (by decide)
    · have ht : p=⟨0,1,3,0⟩ := identifies p ⟨0,1,3,0⟩ hy
      subst p
      exact special_returns ((0,0),⟨0,1,3,0⟩) (by decide)
  · obtain ⟨g,hm,hy⟩ := h
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hm
    change i<6 at hi
    subst g
    interval_cases i
    · exact Or.inl (twice1_0 p hp hy)
    · exact Or.inl (twice1_1 p hp hy)
    · have ht : p=⟨1,0,1,0⟩ := identifies p ⟨1,0,1,0⟩ hy
      subst p
      exact special_returns ((2,-1),⟨1,0,1,0⟩) (by decide)
    · have ht : p=⟨1,0,1,2⟩ := identifies p ⟨1,0,1,2⟩ hy
      subst p
      exact special_returns ((2,-1),⟨1,0,1,2⟩) (by decide)
    · have ht : p=⟨1,1,1,2⟩ := identifies p ⟨1,1,1,2⟩ hy
      subst p
      exact special_returns ((2,-1),⟨1,1,1,2⟩) (by decide)
    · have ht : p=⟨1,2,1,0⟩ := identifies p ⟨1,2,1,0⟩ hy
      subst p
      exact special_returns ((2,-1),⟨1,2,1,0⟩) (by decide)
  · obtain ⟨g,hm,hy⟩ := h
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hm
    change i<3 at hi
    subst g
    interval_cases i
    · have ht : p=⟨1,0,0,0⟩ := identifies p ⟨1,0,0,0⟩ hy
      subst p
      exact special_returns ((1,2),⟨1,0,0,0⟩) (by decide)
    · have ht : p=⟨1,2,0,0⟩ := identifies p ⟨1,2,0,0⟩ hy
      subst p
      exact special_returns ((1,2),⟨1,2,0,0⟩) (by decide)
    · have ht : p=⟨1,0,2,0⟩ := identifies p ⟨1,0,2,0⟩ hy
      subst p
      exact special_returns ((1,2),⟨1,0,2,0⟩) (by decide)
  · obtain ⟨g,hm,hy⟩ := h
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hm
    change i<2 at hi
    subst g
    interval_cases i
    · have ht : p=⟨0,1,0,0⟩ := identifies p ⟨0,1,0,0⟩ hy
      subst p
      exact special_returns ((-1,3),⟨0,1,0,0⟩) (by decide)
    · have ht : p=⟨0,1,0,1⟩ := identifies p ⟨0,1,0,1⟩ hy
      subst p
      exact special_returns ((-1,3),⟨0,1,0,1⟩) (by decide)
  · obtain ⟨g,hm,hy⟩ := h
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hm
    change i<2 at hi
    subst g
    interval_cases i
    · have ht : p=⟨0,0,4,0⟩ := identifies p ⟨0,0,4,0⟩ hy
      subst p
      exact special_returns ((1,-3),⟨0,0,4,0⟩) (by decide)
    · have ht : p=⟨0,0,4,2⟩ := identifies p ⟨0,0,4,2⟩ hy
      subst p
      exact special_returns ((1,-3),⟨0,0,4,2⟩) (by decide)
  · obtain ⟨g,hm,hy⟩ := h
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hm
    change i<2 at hi
    subst g
    interval_cases i
    · exact Or.inl (twice5_0 p hp hy)
    · have ht : p=⟨0,3,0,3⟩ := identifies p ⟨0,3,0,3⟩ hy
      subst p
      exact special_returns ((-2,1),⟨0,3,0,3⟩) (by decide)
  · obtain ⟨g,hm,hy⟩ := h
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hm
    change i<1 at hi
    subst g
    interval_cases i
    · have ht : p=⟨0,1,2,3⟩ := identifies p ⟨0,1,2,3⟩ hy
      subst p
      exact special_returns ((-1,-2),⟨0,1,2,3⟩) (by decide)

theorem period_spectrum (s : State) (m : s.1∈offsets) (v : Valid s) (h : Listed s) :
    Function.minimalPeriod advance (some s) ∈ [1,2,3,6,7] := by
  rcases listed_short s m v h with h | h | h | h
  · have pt : Function.IsPeriodicPt advance 2 (some s) := h
    have divides := pt.minimalPeriod_dvd
    have pos := pt.minimalPeriod_pos (by decide : 0<2)
    have le := pt.minimalPeriod_le (by decide : 0<2)
    generalize Function.minimalPeriod advance (some s) = k at *
    interval_cases k <;> norm_num at *
  · have pt : Function.IsPeriodicPt advance 3 (some s) := h
    have divides := pt.minimalPeriod_dvd
    have pos := pt.minimalPeriod_pos (by decide : 0<3)
    have le := pt.minimalPeriod_le (by decide : 0<3)
    generalize Function.minimalPeriod advance (some s) = k at *
    interval_cases k <;> norm_num at *
  · have pt : Function.IsPeriodicPt advance 6 (some s) := h
    have divides := pt.minimalPeriod_dvd
    have pos := pt.minimalPeriod_pos (by decide : 0<6)
    have le := pt.minimalPeriod_le (by decide : 0<6)
    generalize Function.minimalPeriod advance (some s) = k at *
    interval_cases k <;> norm_num at *
  · have pt : Function.IsPeriodicPt advance 7 (some s) := h
    have divides := pt.minimalPeriod_dvd
    have pos := pt.minimalPeriod_pos (by decide : 0<7)
    have le := pt.minimalPeriod_le (by decide : 0<7)
    generalize Function.minimalPeriod advance (some s) = k at *
    interval_cases k <;> norm_num at *


/-- Every non-repdigit histogram orbit has one of the five stated least periods. -/
theorem cycle_period_spectrum (o : ℕ → State) (n : ℕ) (hn : 0<n) (cycle : Function.Periodic o n)
    (digits : ∀ i, Valid (o i)) (steps : ∀ i, next (o i)=some (o (i+1))) :
    Function.minimalPeriod advance (some (o 0)) ∈ [1,2,3,6,7] := by
  have mode : (o 0).1 ∈ offsets := by
    rw [← cycle 0]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simpa using next_offsets _ _ (steps j)
  exact period_spectrum _ mode (digits 0) (complete_catalogue o n hn cycle digits steps 0)

private theorem period_of_first_return (s : State) (k : ℕ) (pos : 0<k) (ret : Returns k s)
    (early : ∀ j : Fin k, 0<j.val → advance^[j.val] (some s) ≠ some s) :
    Function.minimalPeriod advance (some s)=k := by
  have pt : Function.IsPeriodicPt advance k (some s) := ret
  apply Nat.le_antisymm (pt.minimalPeriod_le pos)
  by_contra! lt
  exact early ⟨_,lt⟩ (pt.minimalPeriod_pos pos) (Function.isPeriodicPt_minimalPeriod _ _)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_five_attained (k : ℕ) (hk : k ∈ [1,2,3,6,7]) :
    ∃ s : State, Valid s ∧ Function.minimalPeriod advance (some s)=k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · refine ⟨((0,0),⟨0,0,1,1⟩),?_,period_of_first_return _ 1 (by decide) (by unfold Returns; decide +kernel) (by decide +kernel)⟩
    simp [Valid,hist,Holds]
  · refine ⟨((-1,3),⟨0,1,0,1⟩),?_,period_of_first_return _ 2 (by decide) (by unfold Returns; decide +kernel) (by decide +kernel)⟩
    simp [Valid,hist,Holds]
  · refine ⟨((2,-1),⟨1,0,1,2⟩),?_,period_of_first_return _ 3 (by decide) (by unfold Returns; decide +kernel) (by decide +kernel)⟩
    simp [Valid,hist,Holds]
  · refine ⟨((0,0),⟨0,1,0,2⟩),?_,period_of_first_return _ 6 (by decide) (by unfold Returns; decide +kernel) (by decide +kernel)⟩
    simp [Valid,hist,Holds]
  · refine ⟨((1,2),⟨1,2,0,0⟩),?_,period_of_first_return _ 7 (by decide) (by unfold Returns; decide +kernel) (by decide +kernel)⟩
    simp [Valid,hist,Holds]

end SixDynamics
