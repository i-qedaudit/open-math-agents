import OddBaseCount

/-! Four excluded pairs when the center is black and both axes have full arms. -/
namespace OddCenterCount
open OddDiagrams OddBorders OddPairWords OddBaseCount OddGridArithmetic

def nearFull (m : ℕ) : Shape m m where
  filled i j := i < m ∧ j < m ∧ (i < m-1 ∨ j < m-1)
  bounds h := ⟨h.1,h.2.1⟩
  lower := by intro i j x y xi yj h; exact ⟨by omega,by omega,by omega⟩

theorem blank_width (m : ℕ) : lastWidth (blank m m)=0 := by
  apply width_eq
  intro j
  change False ↔ j < 0
  simp

theorem blank_height (m : ℕ) : lastHeight (blank m m)=0 := by
  apply height_eq
  intro i
  change False ↔ i < 0
  simp

theorem near_width (m : ℕ) : lastWidth (nearFull m)=m-1 := by
  apply width_eq
  intro j
  change (m-1 < m ∧ j < m ∧ (m-1 < m-1 ∨ j < m-1)) ↔ j < m-1
  omega

theorem near_height (m : ℕ) : lastHeight (nearFull m)=m-1 := by
  apply height_eq
  intro i
  change (i < m ∧ m-1 < m ∧ (i < m-1 ∨ m-1 < m-1)) ↔ i < m-1
  omega

theorem blank_compatible {m : ℕ} (hm : 2 ≤ m) (d : Shape m m) :
    compatible (blank m m) d ↔ d=full m m ∨ d=nearFull m := by
  simp only [compatible,blank_width,blank_height,zero_add]
  constructor
  · rintro ⟨w,h⟩
    by_cases f : d=full m m
    · exact Or.inl f
    · right
      have proper := proper_edges d f
      apply OddDiagrams.ext
      intro i j
      change d.filled i j ↔ i < m ∧ j < m ∧ (i < m-1 ∨ j < m-1)
      constructor
      · intro yes
        have z := d.bounds yes
        have no : i ≠ m-1 ∨ j ≠ m-1 := by
          by_contra! both
          exact f (full_of_corner (by simpa only [both.1,both.2] using yes))
        exact ⟨z.1,z.2,by omega⟩
      · rintro ⟨ib,jb,top|left⟩
        · exact d.lower le_rfl (by omega) ((mem_height d i (m-1)).mpr (by change i < lastHeight d; omega))
        · exact d.lower (by omega) le_rfl ((mem_width d (m-1) j).mpr (by change j < lastWidth d; omega))
  · rintro (rfl|rfl)
    · rw [width_full (by omega),height_full (by omega)]
      omega
    · rw [near_width,near_height]
      omega

theorem compat_swap {m : ℕ} (a b : Shape m m) : compatible a b ↔ compatible b a := by
  unfold compatible
  rw [Nat.add_comm (lastWidth a),Nat.add_comm (lastHeight a)]

def EmptySide {m : ℕ} (p : Pairs m) : Prop := p.val.1=blank m m ∨ p.val.2=blank m m

noncomputable def exceptions {m : ℕ} (hm : 2 ≤ m) :
    (Bool × Bool) ≃ {p : Pairs m // EmptySide p} := by
  let empty := blank m m
  let almost := nearFull m
  let whole := full m m
  have wp : lastWidth whole=m := width_full (by omega)
  have ep : lastWidth empty=0 := blank_width m
  have ap : lastWidth almost=m-1 := near_width m
  have es : empty ≠ whole := by intro e; rw [e] at ep; omega
  have ea : empty ≠ almost := by intro e; rw [e] at ep; omega
  have wa : whole ≠ almost := by intro e; rw [e] at wp; omega
  let big (b : Bool) := if b then whole else almost
  have yes (b : Bool) : compatible empty (big b) := (blank_compatible hm _).mpr (by cases b <;> simp [big,whole,almost])
  let encode : Bool × Bool → {p : Pairs m // EmptySide p}
    | (true,b) => ⟨⟨(empty,big b),yes b⟩,Or.inl rfl⟩
    | (false,b) => ⟨⟨(big b,empty),(compat_swap ..).mp (yes b)⟩,Or.inr rfl⟩
  apply Equiv.ofBijective encode
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have pair := congrArg (fun z : {p : Pairs m // EmptySide p} => z.val.val) eq
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all [encode,big,Ne.symm es,Ne.symm ea,Ne.symm wa]
  · rintro ⟨⟨⟨a,b⟩,legal⟩,e⟩
    change a=empty ∨ b=empty at e
    rcases e with rfl|rfl
    · rcases (blank_compatible hm _).mp legal with rfl|rfl
      · exact ⟨(true,true),rfl⟩
      · exact ⟨(true,false),rfl⟩
    · rcases (blank_compatible hm _).mp ((compat_swap ..).mp legal) with rfl|rfl
      · exact ⟨(false,true),rfl⟩
      · exact ⟨(false,false),rfl⟩

theorem black_axes {m : ℕ} (hm : 2 ≤ m) :
    (Nat.card {p : Pairs m // ¬EmptySide p} : ℤ)=basePairs m-4 := by
  classical
  have n := Nat.card_congr (exceptions hm)
  have four : Nat.card (Bool × Bool)=4 := by simp [Nat.card_eq_fintype_card]
  have all := Nat.card_congr (Equiv.sumCompl (@EmptySide m))
  rw [Nat.card_sum] at all
  have white := white_axes (show 0 < m by omega)
  omega

end OddCenterCount
