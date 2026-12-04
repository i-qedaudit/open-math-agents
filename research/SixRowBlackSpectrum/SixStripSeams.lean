import SixStripBits

/-! Boundary seams and the order of the black intervals are tests on individual rows. -/
namespace SixStripSeams
open SixStripData SixStripBits

theorem or_small {a b : ℕ} (ha : a<64) (hb : b<64) : (a ||| b)<64 :=
  (by decide +kernel : ∀ i j : Fin 64, ((i:ℕ) ||| (j:ℕ))<64) ⟨_,ha⟩ ⟨_,hb⟩

theorem subset_table : ∀ a b : Fin 64, (((a:ℕ) &&& (b:ℕ))==a)=true ↔
    ∀ i : Fin 6, (a:ℕ).testBit i=true → (b:ℕ).testBit i=true := by decide +kernel

theorem frame_semantics (f : ℕ) : frameOK f=true ↔
    ∀ i : Fin 6, (bit f i 0=true → bit f i 1=true) ∧ (bit f i 1=true → bit f i 2=true) := by
  unfold frameOK bit
  rw [Bool.and_eq_true,subset_table ⟨_,(palette f 0).1⟩ ⟨_,(palette f 1).1⟩,
      subset_table ⟨_,(palette f 1).1⟩ ⟨_,(palette f 2).1⟩]
  aesop

theorem neg_true (v : Bool) : (!v)=true ↔ v=false := by cases v <;> decide
theorem neg_false (v : Bool) : (!v)=false ↔ v=true := by cases v <;> decide

theorem shared_black {a b : ℕ} (ha : a<64) (hb : b<64) :
    disjoint (blackMask a) (blackMask b)=true ↔ ∀ i : Fin 6, a.testBit i=false → b.testBit i=true := by
  rw [no_overlap_table ⟨_,complement_small ha⟩ ⟨_,complement_small hb⟩]
  simp only [complement_bit (Fin.isLt _),neg_true,neg_false]

theorem starts_semantics (f x : ℕ) : starts f x=true ↔ step (col f 2) (col x 0) ∧
    ∀ i : Fin 6, ∀ d : Fin 3, bit f i d=false → bit x i d=true := by
  simp only [starts,Bool.and_eq_true,overlap_iff (palette ..).1 (palette ..).1,
    shared_black (palette ..).1 (palette ..).1,bit]
  constructor
  · rintro ⟨⟨⟨bridge,a⟩,b⟩,c⟩
    refine ⟨bridge,?_⟩
    intro i d
    fin_cases d <;> first | exact a i | exact b i | exact c i
  · rintro ⟨bridge,each⟩
    exact ⟨⟨⟨bridge,fun i => each i 0⟩,fun i => each i 1⟩,fun i => each i 2⟩

def Forward (p q : Fin 4 → Bool) := ∀ i j : Fin 4, p i=false → q j=false → i ≤ j
instance (p q : Fin 4 → Bool) : Decidable (Forward p q) := by unfold Forward; infer_instance

theorem forward_test : ∀ p q : Fin 4 → Bool, Forward p q ↔
    ((p 1=false ∨ p 2=false ∨ p 3=false) → q 0=true) ∧
    ((p 2=false ∨ p 3=false) → q 1=true) ∧ (p 3=false → q 2=true) := by decide +kernel

theorem disjoint_two {a b c : ℕ} (ha : a<64) (hb : b<64) (hc : c<64) :
    disjoint (blackMask a ||| blackMask b) (blackMask c)=true ↔
    ∀ i : Fin 6, (a.testBit i=false ∨ b.testBit i=false) → c.testBit i=true := by
  rw [no_overlap_table ⟨_,or_small (complement_small ha) (complement_small hb)⟩ ⟨_,complement_small hc⟩]
  simp only [Nat.testBit_or,Bool.or_eq_true,complement_bit (Fin.isLt _),neg_true,neg_false]

theorem disjoint_three {a b c d : ℕ} (ha : a<64) (hb : b<64) (hc : c<64) (hd : d<64) :
    disjoint (blackMask a ||| blackMask b ||| blackMask c) (blackMask d)=true ↔
    ∀ i : Fin 6, (a.testBit i=false ∨ b.testBit i=false ∨ c.testBit i=false) → d.testBit i=true := by
  rw [no_overlap_table ⟨_,or_small (or_small (complement_small ha) (complement_small hb)) (complement_small hc)⟩
      ⟨_,complement_small hd⟩]
  simp only [Nat.testBit_or,Bool.or_eq_true,complement_bit (Fin.isLt _),neg_true,neg_false,or_assoc]

theorem ordered_semantics (x y : ℕ) : ordered x y=true ↔ step (col x 3) (col y 0) ∧
    ∀ i : Fin 6, Forward (fun d => bit x i d) (fun d => bit y i d) := by
  simp only [ordered,Bool.and_eq_true,overlap_iff (palette ..).1 (palette ..).1,bit,
    disjoint_three (palette ..).1 (palette ..).1 (palette ..).1 (palette ..).1,
    disjoint_two (palette ..).1 (palette ..).1 (palette ..).1,shared_black (palette ..).1 (palette ..).1]
  constructor
  · rintro ⟨⟨⟨bridge,p⟩,q⟩,r⟩
    exact ⟨bridge,fun i => (forward_test _ _).mpr ⟨p i,q i,r i⟩⟩
  · rintro ⟨bridge,h⟩
    have data (i : Fin 6) := (forward_test _ _).mp (h i)
    exact ⟨⟨⟨bridge,fun i => (data i).1⟩,fun i => (data i).2.1⟩,fun i => (data i).2.2⟩

end SixStripSeams
