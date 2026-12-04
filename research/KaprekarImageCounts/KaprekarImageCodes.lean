import KaprekarImageGaps

/-! Canonical endpoint labels and folded middle-gap multiplicities. -/
namespace KaprekarImageCodes
open KaprekarHistograms KaprekarImageWords KaprekarImageGaps Set

def half (b : ℕ) := b/2
def rank (b : ℕ) := (b+1)/2
def fold (b p : ℕ) := min p (top b-p)
def label (b p : ℕ) := min p (b-p)
def lower (a d : ℕ) := min (a-1) d

inductive Code where
  | flat
  | one (j : ℕ)
  | many (a d : ℕ) (ps : Multiset ℕ)
  deriving DecidableEq

def admissible (b w : ℕ) : Code → Prop
  | .flat => True
  | .one j => 2≤w ∧ j<rank b
  | .many a d ps => 1≤a ∧ a≤half b ∧ 1≤d ∧ d≤half b ∧
      (∀ j∈ps, lower a d≤j ∧ j<rank b) ∧ 2*(ps.card+2)≤w

def solo (b : ℕ) (pad : Bool) (j : ℕ) : Hist b :=
  if !pad && j==0 then u b (top b) else pair b j

def value (b : ℕ) (pad : Bool) (w : ℕ) : Code → Hist b
  | .flat => flatValue b pad w
  | .one j => solo b pad j + (w-2) • u b (top b)
  | .many a d ps => marks b (b-a) d + mass b ps + (w-2*(ps.card+2)) • u b (top b)

theorem fold_small {b p : ℕ} (hb : 2≤b) : fold b p<rank b := by
  unfold fold rank top at *; omega

theorem label_bounds {b p : ℕ} (p1 : 1≤p) (pb : p<b) : 1≤label b p ∧ label b p≤half b := by
  unfold label half; omega

theorem pair_fold {b p : ℕ} (hp : p≤top b) : pair b (fold b p)=pair b p := by
  by_cases h : p≤top b-p
  · simp [fold,h]
  · rw [fold,min_eq_right (by omega)]
    simp only [pair,show top b-(top b-p)=p by omega,add_comm]

private theorem one_fold {b a : ℕ} (hb : 2≤b) (pa : 1≤a) (ab : a<b) (pad : Bool) (z : ℕ) :
    oneValue b pad a z=solo b pad (fold b (a-1))+z • u b (top b) := by
  have ht : a-1≤top b := by unfold top; omega
  have comp : top b-(a-1)=b-a := by unfold top; omega
  have eq : fold b (a-1)=0 ↔ a=1 := by unfold fold top; omega
  have normal : pair b (fold b (a-1)) = u b (b-a)+u b (a-1) := by
    rw [pair_fold ht,pair,comp,add_comm]
  cases pad <;> by_cases h : a=1
  · subst a; simp [oneValue,solo,fold,top]
  · simp [oneValue,solo,h,eq,normal]
  · subst a; simp [oneValue,solo,fold,pair,top,add_comm]
  · simp [oneValue,solo,normal]

private theorem mark_labels {b a d : ℕ} (d1 : 1≤d) (da : d≤a) (ab : a<b) :
    marks b (b-label b a) (label b d)=marks b a d := by
  simp only [label,marks,Nat.min_def]
  split_ifs <;> unfold top <;>
    simp only [show b-(b-a)=a by omega,
      show b-1-(b-d)=d-1 by omega,show b-d-1=b-1-d by omega] <;> ac_rfl

private def unfoldGap (b d j : ℕ) := if d≤j then j else top b-j

private theorem lift_gap {b a d j : ℕ} (a1 : 1≤a) (ah : a≤half b) (d1 : 1≤d)
    (dh : d≤half b) (jl : lower a d≤j) (jr : j<rank b) :
    d≤unfoldGap b d j ∧ unfoldGap b d j≤b-a ∧ fold b (unfoldGap b d j)=j := by
  unfold unfoldGap fold lower half rank top at *
  split <;> omega

private theorem mass_map {b : ℕ} (ps : Multiset ℕ) (f : ℕ → ℕ)
    (eq : ∀ p∈ps, pair b (f p)=pair b p) : mass b (ps.map f)=mass b ps := by
  unfold mass
  rw [Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl eq)

/-- Complete image of either convention, parametrized without any search over input integers. -/
theorem canonical {b : ℕ} (hb : 2≤b) (pad : Bool) (w : ℕ) (y : Hist b) :
    y∈wordImage b pad w ↔ ∃ c, admissible b w c ∧ value b pad w c=y := by
  rw [raw_image hb]
  constructor
  · rintro (rfl|⟨a,z,pa,ab,sz,rfl⟩|⟨a,d,ps,z,pd,da,ab,range,sz,rfl⟩)
    · exact ⟨.flat,trivial,rfl⟩
    · refine ⟨.one (fold b (a-1)),⟨by omega,fold_small hb⟩,?_⟩
      simp only [value,show w-2=z by omega,one_fold hb pa ab pad z]
    · let t := ps.map (fold b)
      have card : t.card=ps.card := Multiset.card_map _ _
      obtain ⟨a1,ah⟩ := label_bounds (pd.trans da) ab
      obtain ⟨d1,dh⟩ := label_bounds pd (da.trans_lt ab)
      have rng : ∀ j∈t, lower (label b a) (label b d)≤j ∧ j<rank b := by
        intro j hj; obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hj
        have hi := range p hp
        unfold lower label fold rank top; omega
      have massEq : mass b t=mass b ps :=
        mass_map ps _ (fun p hp => pair_fold (by have := range p hp; unfold top; omega))
      refine ⟨.many (label b a) (label b d) t,⟨a1,ah,d1,dh,rng,by omega⟩,?_⟩
      simp only [value,manyValue,mark_labels pd da ab,massEq,show w-2*(t.card+2)=z by omega]
  · rintro ⟨c,ok,rfl⟩
    cases c with
    | flat => exact .inl rfl
    | one j =>
      obtain ⟨ww,jr⟩ := ok
      have ab : j+1<b := by unfold rank at jr; omega
      have eq : fold b (j+1-1)=j := by unfold fold rank top at *; omega
      refine .inr (.inl ⟨j+1,w-2,by omega,ab,by omega,?_⟩)
      simp only [value,one_fold hb (by omega : 1≤j+1) ab pad _,eq]
    | many a d ps =>
      obtain ⟨a1,ah,d1,dh,rng,sz⟩ := ok
      let t := ps.map (unfoldGap b d)
      have card : t.card=ps.card := Multiset.card_map _ _
      have lift (j : ℕ) (hj : j∈ps) := lift_gap a1 ah d1 dh (rng j hj).1 (rng j hj).2
      have da : d≤b-a := by unfold half at *; omega
      have ab : b-a<b := by omega
      refine .inr (.inr ⟨b-a,d,t,w-2*(ps.card+2),d1,da,ab,?_,by omega,?_⟩)
      · intro p hp; obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hp; exact ⟨(lift j hj).1,(lift j hj).2.1⟩
      · have eq : mass b t=mass b ps := mass_map ps _ (fun j hj => by
          have h := lift j hj
          rw [← pair_fold (b:=b) (p:=unfoldGap b d j) (by unfold top; omega),h.2.2])
        simp only [value,manyValue,eq]

end KaprekarImageCodes
