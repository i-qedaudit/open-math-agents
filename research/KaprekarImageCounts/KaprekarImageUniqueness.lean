import KaprekarImageSignature
import KaprekarImageReadout

/-! Every admissible endpoint and multiset code describes a different output histogram. -/
namespace KaprekarImageUniqueness
open KaprekarHistograms KaprekarImageGaps KaprekarImageCodes KaprekarImageSignature KaprekarImageReadout

private theorem flat_read {b j : ℕ} (jb : j<b) (pos : 0<j) (pad : Bool) (w : ℕ) :
    read jb (value b pad w .flat)=0 := by
  cases pad <;> simp only [value,flatValue,Bool.false_eq_true,if_false,if_true,
    map_zero,map_nsmul,read_u,if_neg (Nat.ne_of_lt pos),nsmul_zero]

private theorem flat_one {b w j : ℕ} (hb : 2≤b) (pad : Bool) (jr : j<rank b) :
    value b pad w .flat ≠ value b pad w (.one j) := by
  intro eq
  by_cases zero : j=0
  · subst j
    have small : top b<b := by unfold top; omega
    have pos : 0<top b := by unfold top; omega
    have measured := congrArg (read small) eq
    rw [flat_read small pos,value,map_add] at measured
    have h : 0<read small (solo b pad 0) := by
      unfold solo
      split <;> simp only [pair,map_add,Nat.sub_zero,read_u,if_true] <;> omega
    omega
  · have jb : j<b := by unfold rank at *; omega
    have measured := congrArg (read jb) eq
    rw [flat_read jb (by omega),value,map_add] at measured
    have h : 0<read jb (solo b pad j) := by
      have e : solo b pad j=pair b j := by simp [solo,zero]
      rw [e,pair,map_add,read_u,if_pos rfl]; omega
    omega

private theorem flat_many {b w a d : ℕ} (pad : Bool) (ap : 1≤a) (ah : a≤half b)
    (ps : Multiset ℕ) : value b pad w .flat ≠ value b pad w (.many a d ps) := by
  intro eq
  have small : a<b := by unfold half at *; omega
  have measured := congrArg (read small) eq
  rw [flat_read small ap,value,marks,show b-(b-a)=a by omega] at measured
  simp only [map_add,read_u,if_true] at measured
  omega

private theorem off_diagonal {b w a d : ℕ} {ps : Multiset ℕ} {y : Code} (hb : 2≤b) (pad : Bool)
    (valid : admissible b w (.many a d ps)) (other : admissible b w y) (ne : a≠d)
    (eq : value b pad w (.many a d ps)=value b pad w y) : ∃ qs, y=.many a d qs := by
  have p : signature a y=1 :=
    (signature_eq hb pad valid other eq a valid.1 valid.2.1).symm.trans (by simp [signature,flag,Ne.symm ne])
  have n : signature d y= -1 :=
    (signature_eq hb pad valid other eq d valid.2.2.1 valid.2.2.2.1).symm.trans (by simp [signature,flag,ne])
  cases y with
  | flat | one => simp [signature] at p
  | many e f qs =>
    have ea : e=a := by
      simp only [signature,flag] at p
      split_ifs at p <;> omega
    have fd : f=d := by
      simp only [signature,flag] at n
      split_ifs at n <;> omega
    exact ⟨qs,ea ▸ fd ▸ rfl⟩

private theorem one_one {b w j k : ℕ} (hb : 2≤b) (pad : Bool) (jr : j<rank b) (kr : k<rank b)
    (eq : value b pad w (.one j)=value b pad w (.one k)) : j=k := by
  obtain ⟨_,ej⟩ := one_normal b pad w j
  obtain ⟨_,ek⟩ := one_normal b pad w k
  exact tokens_injective pad (recover hb (one_bounds pad jr) (one_bounds pad kr) (ej.symm.trans (eq.trans ek)))

private theorem one_many {b w j a d : ℕ} {ps : Multiset ℕ} (hb : 2≤b) (pad : Bool)
    (one : admissible b w (.one j)) (many : admissible b w (.many a d ps)) :
    value b pad w (.one j)≠value b pad w (.many a d ps) := by
  intro eq
  by_cases ne : a≠d
  · obtain ⟨_,h⟩ := off_diagonal hb pad many one ne eq.symm
    cases h
  · have ad : a=d := by omega
    subst d
    obtain ⟨p,h,_,_,bound,_⟩ := many
    obtain ⟨_,ej⟩ := one_normal b pad w j
    obtain ⟨_,ea⟩ := diagonal_normal hb p h w pad ps
    have recov := recover hb (one_bounds pad one.2) (fun k hk => (diagonal_bounds hb p h bound k hk).2)
      (ej.symm.trans (eq.trans ea))
    have cap := congrArg Multiset.card recov
    simp only [diagonal,Multiset.card_cons,singleTokens] at cap
    split at cap <;> simp at cap

private theorem many_many {b w a d e f : ℕ} {ps qs : Multiset ℕ} (hb : 2≤b) (pad : Bool)
    (xp : admissible b w (.many a d ps)) (yp : admissible b w (.many e f qs))
    (eq : value b pad w (.many a d ps)=value b pad w (.many e f qs)) :
    Code.many a d ps=.many e f qs := by
  by_cases ne : a≠d
  · obtain ⟨v,hv⟩ := off_diagonal hb pad xp yp ne eq
    cases hv
    obtain ⟨_,_,_,_,pr,_⟩ := xp
    obtain ⟨_,_,_,_,qr,_⟩ := yp
    have unmarked : mass b ps+(w-2*(ps.card+2)) • u b (top b)=
        mass b qs+(w-2*(qs.card+2)) • u b (top b) :=
      add_left_cancel (a:=marks b (b-a) d) (by simpa only [value,add_assoc] using eq)
    rw [recover hb (fun j hj => (pr j hj).2) (fun j hj => (qr j hj).2) unmarked]
  · have ad : a=d := by omega
    subst d
    by_cases off : e≠f
    · obtain ⟨_,h⟩ := off_diagonal hb pad yp xp off eq.symm
      cases h; contradiction
    · have ef : e=f := by omega
      subst f
      obtain ⟨pa,ah,_,_,pr,_⟩ := xp
      obtain ⟨pe,eh,_,_,qr,_⟩ := yp
      obtain ⟨_,left⟩ := diagonal_normal hb pa ah w pad ps
      obtain ⟨_,right⟩ := diagonal_normal hb pe eh w pad qs
      have recov := recover hb (fun j hj => (diagonal_bounds hb pa ah pr j hj).2)
        (fun j hj => (diagonal_bounds hb pe eh qr j hj).2) (left.symm.trans (eq.trans right))
      obtain ⟨rfl,rfl⟩ := diagonal_injective hb pa ah pe eh pr qr recov
      rfl

theorem injective {b w : ℕ} (hb : 2≤b) (pad : Bool) :
    Set.InjOn (value b pad w) {c | admissible b w c} := by
  intro x hx y hy h
  change admissible b w x at hx
  change admissible b w y at hy
  cases x with
  | flat =>
    cases y with
    | flat => rfl
    | one j => exact (flat_one hb pad hy.2 h).elim
    | many a d ps => exact (flat_many pad hy.1 hy.2.1 ps h).elim
  | one j =>
    cases y with
    | flat => exact (flat_one hb pad hx.2 h.symm).elim
    | one k => exact congrArg Code.one (one_one hb pad hx.2 hy.2 h)
    | many a d ps => exact (one_many hb pad hx hy h).elim
  | many a d ps =>
    cases y with
    | flat => exact (flat_many pad hx.1 hx.2.1 ps h.symm).elim
    | one k => exact (one_many hb pad hy hx h.symm).elim
    | many e f qs => exact many_many hb pad hx hy h

end KaprekarImageUniqueness
