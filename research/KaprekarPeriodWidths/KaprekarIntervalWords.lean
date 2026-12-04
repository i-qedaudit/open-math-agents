import KaprekarHistograms

/-! Sorted words as a nested list of unequal pairs enclosing a constant center. -/
namespace KaprekarIntervalWords
open KaprekarHistograms KaprekarWidth KaprekarDigits
abbrev Edge (b : ℕ) := Fin b × Fin b
def gap {b : ℕ} (e : Edge b) := digit e.2-digit e.1
def encloses {b : ℕ} (o i : Edge b) := digit o.1≤digit i.1 ∧ digit i.2≤digit o.2
def around {b : ℕ} (m : Fin b) (e : Edge b) :=
  digit e.1 < digit e.2 ∧ digit e.1 ≤ digit m ∧ digit m ≤ digit e.2
def good {b : ℕ} (m : Fin b) (es : List (Edge b)) :=
  es.Pairwise encloses ∧ ∀ e ∈ es, around m e

def word {b : ℕ} (m : Fin b) (z : ℕ) : List (Edge b) → List ℤ
  | [] => List.replicate z (digit m)
  | e::es => digit e.1 :: (word m z es ++ [digit e.2])

theorem membership {b : ℕ} (m : Fin b) (z : ℕ) (es : List (Edge b)) {a : ℤ}
    (ha : a ∈ word m z es) : a=digit m ∨ ∃ e ∈ es, a=digit e.1 ∨ a=digit e.2 := by
  induction es with
  | nil => exact .inl (List.mem_replicate.mp ha).2
  | cons e es ih =>
    simp only [word,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at ha
    rcases ha with h|(h|h)
    · exact .inr ⟨e,by simp,.inl h⟩
    · rcases ih h with h|⟨q,hm,hq⟩
      · exact .inl h
      · exact .inr ⟨q,by simp [hm],hq⟩
    · exact .inr ⟨e,by simp,.inr h⟩

theorem valid_word {b : ℕ} (m : Fin b) (z : ℕ) (es : List (Edge b)) : valid b (word m z es) := by
  have bound (i : Fin b) : 0≤digit i ∧ digit i<b := by unfold digit; omega
  intro a ha
  rcases membership m z es ha with rfl|⟨e,_,h|h⟩
  · exact bound _
  · rw [h]; exact bound _
  · rw [h]; exact bound _

theorem build {b : ℕ} {m : Fin b} (z : ℕ) {es : List (Edge b)} (ok : good m es) :
    (word m z es).Pairwise (·≤·) ∧ Peel (word m z es) (es.map gap) z := by
  induction es with
  | nil => exact ⟨List.pairwise_replicate.mpr (.inr le_rfl),.flat _ _⟩
  | cons e es ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ok.1
    have he := ok.2 e (by simp)
    have inner := fun i hi => ok.2 i (List.mem_cons_of_mem e hi)
    obtain ⟨ord,peel⟩ := ih ⟨tail,inner⟩
    have bound : ∀ a ∈ word m z es, digit e.1 ≤ a ∧ a ≤ digit e.2 := by
      intro a ha
      rcases membership m z es ha with eq|⟨i,hi,eq|eq⟩
      · exact eq ▸ he.2
      · have inc := first i hi
        have lt := (inner i hi).1
        exact eq ▸ ⟨inc.1,lt.le.trans inc.2⟩
      · have inc := first i hi
        have lt := (inner i hi).1
        exact eq ▸ ⟨inc.1.trans lt.le,inc.2⟩
    refine ⟨List.pairwise_cons.mpr ⟨?_,List.pairwise_append.mpr ⟨ord,by simp,?_⟩⟩,
      .wrap _ _ he.1 peel⟩
    · intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact (bound _ h).1
      · exact List.mem_singleton.mp h ▸ he.1.le
    · intro a ha v hv
      exact List.mem_singleton.mp hv ▸ (bound _ ha).2

private theorem extract_between {b : ℕ} {s p : List ℤ} {z : ℕ} (peel : Peel s p z)
    (ord : s.Pairwise (·≤·)) (lo hi : ℤ) (blo : 0≤lo) (bhi : hi<(b:ℤ)) (range : lo≤hi)
    (bounds : ∀ d∈s, lo≤d ∧ d≤hi) :
    ∃ (m : Fin b) (es : List (Edge b)), (lo≤digit m ∧ digit m≤hi) ∧ good m es ∧
      (∀ e∈es, lo≤digit e.1 ∧ digit e.2≤hi) ∧ s=word m z es ∧ p=es.map gap := by
  induction peel generalizing lo hi with
  | flat j n =>
    by_cases empty : n=0
    · subst n
      let m : Fin b := ⟨lo.toNat,by omega⟩
      have eq : digit m=lo := Int.toNat_of_nonneg blo
      exact ⟨m,[],by simp [eq,range],⟨by simp,by simp⟩,by simp,rfl,rfl⟩
    · have hj := bounds j (by simp [empty])
      let m : Fin b := ⟨j.toNat,by omega⟩
      have eq : digit m=j := Int.toNat_of_nonneg (by omega)
      exact ⟨m,[],eq ▸ hj,⟨by simp,by simp⟩,by simp,by simp [word,eq],rfl⟩
  | @wrap w p z l h lt pp ih =>
    obtain ⟨left,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨order,_,right⟩ := List.pairwise_append.mp tail
    have bl := bounds l (by simp)
    have bh := bounds h (by simp)
    let dl : Fin b := ⟨l.toNat,by omega⟩
    let dh : Fin b := ⟨h.toNat,by omega⟩
    have el : digit dl=l := Int.toNat_of_nonneg (by omega)
    have eh : digit dh=h := Int.toNat_of_nonneg (by omega)
    obtain ⟨m,es,mc,ok,within,sw,sg⟩ := ih order l h (by omega) (by omega) lt.le
      (fun d hd => ⟨left _ (by simp [hd]),right d hd h (by simp)⟩)
    let e : Edge b := (dl,dh)
    have goodE : around m e := by simpa only [around,e,el,eh] using And.intro lt mc
    have encl : ∀ i ∈ es, encloses e i := by simpa only [encloses,e,el,eh] using within
    refine ⟨m,e::es,⟨by omega,by omega⟩,⟨List.pairwise_cons.mpr ⟨encl,ok.1⟩,?_⟩,?_,?_,?_⟩
    · intro i hi; rcases List.mem_cons.mp hi with rfl|hi
      · exact goodE
      · exact ok.2 i hi
    · intro i hi; rcases List.mem_cons.mp hi with rfl|hi
      · simpa only [e,el,eh] using And.intro bl.1 bh.2
      · have bi := within i hi; exact ⟨bl.1.trans bi.1,bi.2.trans bh.2⟩
    · simp [word,e,el,eh,sw]
    · simp [e,gap,sg,el,eh]

theorem extract {b : ℕ} (hb : 2≤b) {s p : List ℤ} {z : ℕ} (peel : Peel s p z)
    (ord : s.Pairwise (·≤·)) (v : valid b s) :
    ∃ (m : Fin b) (es : List (Edge b)), good m es ∧ s=word m z es ∧ p=es.map gap := by
  obtain ⟨m,es,_,ok,_,h,q⟩ := extract_between (b:=b) peel ord 0 ((b:ℤ)-1) (by omega) (by omega)
    (by omega) (fun d hd => by have := v d hd; omega)
  exact ⟨m,es,ok,h,q⟩

end KaprekarIntervalWords
