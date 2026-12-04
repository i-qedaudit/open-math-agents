import FerlandBounds

/-! Reversal exchanges white run starts and ends; paired rows have the same clue count. -/
namespace SixReversal
open WeakLines Finset FerlandBounds
open WeakGrid (Board)

def endings (n : ℕ) (w : Line) := (range n).filter (fun i => w i=true ∧ (i+1=n ∨ w (i+1)=false))
def adjacentLeft (n : ℕ) (w : Line) := (whites n w).filter (fun i => i+1<n ∧ w (i+1)=true)
def adjacentRight (n : ℕ) (w : Line) := (whites n w).filter (fun i => 0 < i ∧ w (i-1)=true)
def rev (n : ℕ) (w : Line) : Line := fun i => w (n-1-i)

theorem adjacent_card (n : ℕ) (w : Line) : (adjacentLeft n w).card=(adjacentRight n w).card := by
  have eq : (adjacentLeft n w).image Nat.succ=adjacentRight n w := by
    ext j
    simp only [adjacentLeft,adjacentRight,whites,mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨i,⟨⟨hn,wi⟩,bound,wn⟩,rfl⟩
      exact ⟨⟨bound,wn⟩,by omega,by simpa using wi⟩
    · rintro ⟨⟨hn,wj⟩,pos,prev⟩
      have e : j-1+1=j := by omega
      exact ⟨j-1,⟨⟨by omega,prev⟩,by omega,e ▸ wj⟩,by omega⟩
  rw [←eq,card_image_of_injective _ Nat.succ_injective]

theorem ends_card (n : ℕ) (w : Line) : (endings n w).card=count n w := by
  have left : (whites n w).filter (fun i => ¬(i+1<n ∧ w (i+1)=true))=endings n w := by
    ext i
    simp only [whites,endings,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨bound,color⟩,stop⟩
      refine ⟨bound,color,?_⟩
      by_cases last : i+1=n
      · exact Or.inl last
      · right
        by_contra! other
        exact stop ⟨by omega,by simpa using other⟩
    · rintro ⟨bound,color,last|black⟩
      · exact ⟨⟨bound,color⟩,fun ⟨less,_⟩ => by omega⟩
      · exact ⟨⟨bound,color⟩,fun ⟨_,white⟩ => by simp [black] at white⟩
  have right : (whites n w).filter (fun i => ¬(0 < i ∧ w (i-1)=true))=starts n w := by
    ext i
    simp only [whites,starts,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨bound,color⟩,stop⟩
      refine ⟨bound,color,?_⟩
      by_cases zero : i=0
      · exact Or.inl zero
      · right
        by_contra! other
        exact stop ⟨by omega,by simpa using other⟩
    · rintro ⟨bound,color,first|black⟩
      · exact ⟨⟨bound,color⟩,fun ⟨pos,_⟩ => by omega⟩
      · exact ⟨⟨bound,color⟩,fun ⟨_,white⟩ => by simp [black] at white⟩
  have a := card_filter_add_card_filter_not (s:=whites n w) (p:=fun i => i+1<n ∧ w (i+1)=true)
  have b := card_filter_add_card_filter_not (s:=whites n w) (p:=fun i => 0 < i ∧ w (i-1)=true)
  rw [left] at a
  rw [right] at b
  change (adjacentLeft n w).card+_= _ at a
  change (adjacentRight n w).card+_= _ at b
  rw [adjacent_card] at a
  unfold count
  omega

theorem rev_count (n : ℕ) (w : Line) : count n (rev n w)=count n w := by
  have eq : starts n (rev n w)=(endings n w).image (fun i => n-1-i) := by
    ext s
    rw [mem_starts,mem_image]
    simp only [rev,endings,mem_filter,mem_range]
    constructor
    · rintro ⟨hs,white,first|before⟩
      · exact ⟨n-1-s,⟨by omega,white,Or.inl (by omega)⟩,by omega⟩
      · by_cases zero : s=0
        · exact ⟨n-1-s,⟨by omega,white,Or.inl (by omega)⟩,by omega⟩
        · exact ⟨n-1-s,⟨by omega,white,Or.inr (by rwa [show n-1-s+1=n-1-(s-1) by omega])⟩,by omega⟩
    · rintro ⟨i,⟨hi,white,last|next⟩,rfl⟩
      · exact ⟨by omega,by rwa [show n-1-(n-1-i)=i by omega],Or.inl (by omega)⟩
      · by_cases last : i+1=n
        · exact ⟨by omega,by rwa [show n-1-(n-1-i)=i by omega],Or.inl (by omega)⟩
        · exact ⟨by omega,by rwa [show n-1-(n-1-i)=i by omega],
            Or.inr (by rwa [show n-1-(n-1-i-1)=i+1 by omega])⟩
  have inj : Set.InjOn (fun i => n-1-i) (endings n w) := by
    intro i hi j hj eq
    have ir := mem_range.mp (mem_filter.mp hi).1
    have jr := mem_range.mp (mem_filter.mp hj).1
    dsimp at eq
    omega
  rw [count,eq,card_image_of_injOn inj,ends_card]

theorem count_congr {n : ℕ} {w v : Line} (eq : ∀ i<n, w i=v i) : count n w=count n v := by
  unfold count
  congr 1
  ext s
  rw [mem_starts,mem_starts]
  by_cases hi : s<n
  · rw [eq s hi,eq (s-1) (by omega)]
  · simp [hi]

theorem paired {n i : ℕ} {g : Board} (ok : Rules 6 n g) (hi : i<6) :
    count n (g (5-i))=count n (g i) := by
  calc
    _ = count n (rev n (g i)) := by
      apply count_congr
      intro j hj
      have h := ok.turn i hi (n-1-j) (by omega)
      rwa [show n-1-(n-1-j)=j by omega] at h
    _ = _ := rev_count _ _

end SixReversal
