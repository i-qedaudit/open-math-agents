import LunarRules

/-! Positive gap lists are canonical coordinates for finite supports containing zero. -/
namespace LunarWords
open LunarRules LunarGaps LunarSupports Finset

def anchors : List ℕ → Finset ℕ
  | [] => {0}
  | g::v => insert 0 ((anchors v).image (g+·))

def Positive (v : List ℕ) := ∀ g∈v, 0<g

theorem pos_cons {g : ℕ} {v : List ℕ} : Positive (g::v) ↔ 0<g ∧ Positive v := by simp [Positive]

theorem zero_mem (v : List ℕ) : 0∈anchors v := by cases v <;> simp [anchors]

theorem member {g k : ℕ} {v : List ℕ} :
    k∈anchors (g::v) ↔ k=0 ∨ ∃ j∈anchors v,g+j=k := by simp [anchors]

theorem shifted {g : ℕ} (pg : 0<g) (v : List ℕ) (k : ℕ) :
    g+k∈anchors (g::v) ↔ k∈anchors v := by
  rw [member]
  constructor
  · rintro (h|⟨j,hj,eq⟩)
    · omega
    · exact Nat.add_left_cancel eq ▸ hj
  · exact fun h => Or.inr ⟨k,h,rfl⟩

theorem first_mem (g : ℕ) (v : List ℕ) : g∈anchors (g::v) :=
  member.mpr (Or.inr ⟨0,zero_mem v,by omega⟩)

theorem first_le {g k : ℕ} {v : List ℕ} (p : 0<k) (hk : k∈anchors (g::v)) : g≤k := by
  rcases member.mp hk with z|⟨j,_,e⟩ <;> omega

theorem last_mem (v : List ℕ) : v.sum∈anchors v := by
  induction v with
  | nil => exact zero_mem _
  | cons h v ih => exact member.mpr (Or.inr ⟨v.sum,ih,by simp⟩)

theorem bounded (v : List ℕ) : ∀ k∈anchors v,k ≤ v.sum := by
  induction v with
  | nil => simp [anchors]
  | cons g v ih =>
    intro k hk
    rcases member.mp hk with rfl|⟨j,hj,rfl⟩
    · omega
    · simpa using Nat.add_le_add_left (ih j hj) g

theorem unique {v w : List ℕ} (pv : Positive v) (pw : Positive w)
    (eq : anchors v=anchors w) : v=w := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons g w =>
      have h := eq.symm ▸ first_mem g w
      have e : g=0 := by simpa [anchors] using h
      have := (pos_cons.mp pw).1
      omega
  | cons g v ih =>
    obtain ⟨pg,pv⟩ := pos_cons.mp pv
    cases w with
    | nil =>
      have h := eq ▸ first_mem g v
      have e : g=0 := by simpa [anchors] using h
      omega
    | cons k w =>
      obtain ⟨pk,pwTail⟩ := pos_cons.mp pw
      have e := (first_le pg (eq ▸ first_mem g v)).antisymm' (first_le pk (eq.symm ▸ first_mem k w))
      subst k
      congr 1
      apply ih pv pwTail
      ext a
      rw [← shifted pg v a,eq,shifted pg w a]

theorem represent {p : ℕ} (a : Finset ℕ) (z : 0∈a) (last : p∈a) (bound : ∀ i∈a,i≤p) :
    ∃ v, Positive v ∧ anchors v=a ∧ v.sum=p := by
  induction p using Nat.strong_induction_on generalizing a with
  | h p ih =>
    by_cases pz : p=0
    · refine ⟨[],by simp [Positive],?_,by simpa using pz.symm⟩
      ext k
      simp only [anchors,mem_singleton]
      exact ⟨fun e => e ▸ z,fun e => by have := bound k e; omega⟩
    let s := a.erase 0
    have ps : p∈s := mem_erase.mpr ⟨pz,last⟩
    let g := s.min' ⟨p,ps⟩
    have gs := s.min'_mem ⟨p,ps⟩
    have good (k : ℕ) (hk : k∈s) : g≤k := s.min'_le _ hk
    have pg : 0<g := by have := (mem_erase.mp gs).1; omega
    let b := s.image (·-g)
    have bz : 0∈b := mem_image.mpr ⟨g,gs,Nat.sub_self _⟩
    have bp : p-g∈b := mem_image.mpr ⟨p,ps,rfl⟩
    have bb (k : ℕ) (hk : k∈b) : k≤p-g := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
      exact Nat.sub_le_sub_right (bound _ (mem_erase.mp hy).2) g
    obtain ⟨v,pv,eq,sv⟩ := ih (p-g) (by omega) b bz bp bb
    refine ⟨g::v,pos_cons.mpr ⟨pg,pv⟩,?_,by simp only [List.sum_cons,sv]; have := good p ps; omega⟩
    ext k
    rw [member,eq]
    constructor
    · rintro (rfl|⟨j,hj,rfl⟩)
      · exact z
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
        have bck : g+(y-g)=y := by have := good y hy; omega
        exact bck.symm ▸ (mem_erase.mp hy).2
    · intro hk
      by_cases kz : k=0
      · exact Or.inl kz
      have hs : k∈s := mem_erase.mpr ⟨kz,hk⟩
      exact Or.inr ⟨k-g,mem_image.mpr ⟨k,hs,rfl⟩,by have := good k hs; omega⟩

theorem one_iff {v : List ℕ} (p : Positive v) :
    1∈anchors v ↔ ∃ t, v=1::t := by
  cases v with
  | nil => simp [anchors]
  | cons g v =>
    have pg := (pos_cons.mp p).1
    constructor
    · intro h
      have := first_le (by decide : 0<1) h
      have eg : g=1 := by omega
      exact ⟨v,by rw [eg]⟩
    · rintro ⟨t,h⟩
      cases h
      exact first_mem _ _

theorem two_iff {v : List ℕ} (p : Positive v) :
    2∈anchors v ↔ (∃ t, v=2::t) ∨ ∃ t, v=1::1::t := by
  cases v with
  | nil => simp [anchors]
  | cons g v =>
    obtain ⟨pg,pv⟩ := pos_cons.mp p
    constructor
    · intro h
      have le := first_le (by decide : 0<2) h
      rcases (show g=2 ∨ g=1 by omega) with rfl|rfl
      · exact Or.inl ⟨v,rfl⟩
      · have hv := (one_iff pv).mp ((shifted (by decide : 0<1) v 1).mp h)
        obtain ⟨t,rfl⟩ := hv
        exact Or.inr ⟨t,rfl⟩
    · rintro (⟨t,h⟩|⟨t,h⟩) <;> cases h
      · exact first_mem _ _
      · exact (shifted (by decide : 0<1) _ 1).mpr (first_mem _ _)

end LunarWords
