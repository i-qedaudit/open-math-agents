import KaprekarDigits

/-!
# Concrete positive cycles of the unpadded decimal Kaprekar map

The infinite seven-cycle family is given by literal digit words in normal
most-significant-first order. Its rotation is verified for every parameter.
-/

namespace DecimalCycles
open KaprekarDigits

def read (w : List ℕ) : ℕ := Nat.ofDigits 10 w.reverse

def qvalue : List ℕ → ℚ
  | [] => 0
  | a::t => a + 10*qvalue t

@[simp] theorem qvalue_nil : qvalue []=0 := rfl
@[simp] theorem qvalue_cons (a : ℕ) (t : List ℕ) : qvalue (a::t)=a+10*qvalue t := rfl

theorem qcast (w : List ℕ) : ((Nat.ofDigits 10 w : ℕ) : ℚ)=qvalue w := by
  induction w with
  | nil => simp [Nat.ofDigits]
  | cons a w ih => simp [Nat.ofDigits,ih]

theorem qappend (a b : List ℕ) : qvalue (a++b)=qvalue a+(10:ℚ)^a.length*qvalue b := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,pow_succ]; ring

theorem qreplicate (t d : ℕ) :
    qvalue (List.replicate t d)=(d:ℚ)*((10:ℚ)^t-1)/9 := by
  induction t with
  | zero => simp
  | succ t ih => simp [List.replicate_succ,ih,pow_succ]; ring

theorem image_of_words {a : ℕ} {w s v : List ℕ} (apos : 0<a)
    (valid : ∀ k ∈ a::w, k<10) (perm : (a::w).Perm s) (sorted : s.Pairwise (·≤·))
    (arith : qvalue s-qvalue s.reverse=qvalue v.reverse) :
    step 10 (read (a::w)) = read v := by
  have digits : Nat.digits 10 (read (a::w))=(a::w).reverse := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro k hk
      exact valid k (List.mem_reverse.mp hk)
    · intro h
      simpa using (Nat.ne_of_gt apos)
  have sorted_eq : sortedDigits 10 (read (a::w))=s := by
    unfold sortedDigits
    rw [digits]
    apply List.Perm.eq_of_pairwise' _ sorted
    · exact (List.mergeSort_perm _ _).trans ((List.reverse_perm _).trans perm)
    · simpa using (List.pairwise_mergeSort (le:=fun c d : ℕ => decide (c≤d))
        (by simp only [decide_eq_true_eq]; omega)
        (by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) (a::w).reverse)
  rw [← qcast,← qcast,← qcast] at arith
  have h : Nat.ofDigits 10 s = Nat.ofDigits 10 s.reverse + (Nat.ofDigits 10 v.reverse : ℕ) := by
    exact_mod_cast (show ((Nat.ofDigits 10 s : ℕ):ℚ) =
      ((Nat.ofDigits 10 s.reverse : ℕ):ℚ) + ((Nat.ofDigits 10 v.reverse : ℕ):ℚ) by linarith)
  unfold step
  rw [sorted_eq,h,Nat.add_sub_cancel_left]
  rfl
-- Seven digit templates.
def word0 (t : ℕ) : List ℕ :=
  [4] ++ List.replicate t 3 ++ [2,0,8,7] ++ List.replicate t 6 ++ [6]
private def ascending0 (t : ℕ) : List ℕ :=
  [0,2] ++ List.replicate t 3 ++ [4,6] ++ List.replicate t 6 ++ [7,8]

def word1 (t : ℕ) : List ℕ :=
  [8,5] ++ List.replicate t 3 ++ [1,7] ++ List.replicate t 6 ++ [4,2]
private def ascending1 (t : ℕ) : List ℕ :=
  [1,2] ++ List.replicate t 3 ++ [4,5] ++ List.replicate t 6 ++ [7,8]

def word2 (t : ℕ) : List ℕ :=
  [7,5] ++ List.replicate t 3 ++ [0,8] ++ List.replicate t 6 ++ [4,3]
private def ascending2 (t : ℕ) : List ℕ :=
  [0,3] ++ List.replicate t 3 ++ [4,5] ++ List.replicate t 6 ++ [7,8]

def word3 (t : ℕ) : List ℕ :=
  [8,4] ++ List.replicate t 3 ++ [0,8] ++ List.replicate t 6 ++ [5,2]
private def ascending3 (t : ℕ) : List ℕ :=
  [0,2] ++ List.replicate t 3 ++ [4,5] ++ List.replicate t 6 ++ [8,8]

def word4 (t : ℕ) : List ℕ :=
  [8,6] ++ List.replicate t 3 ++ [0,8] ++ List.replicate t 6 ++ [3,2]
private def ascending4 (t : ℕ) : List ℕ :=
  [0,2,3] ++ List.replicate t 3 ++ [6] ++ List.replicate t 6 ++ [8,8]

def word5 (t : ℕ) : List ℕ :=
  [8,6] ++ List.replicate t 3 ++ [2,6] ++ List.replicate t 6 ++ [3,2]
private def ascending5 (t : ℕ) : List ℕ :=
  [2,2,3] ++ List.replicate t 3 ++ [6,6] ++ List.replicate t 6 ++ [8]

def word6 (t : ℕ) : List ℕ :=
  [6,4] ++ List.replicate t 3 ++ [2,6] ++ List.replicate t 6 ++ [5,4]
private def ascending6 (t : ℕ) : List ℕ :=
  [2] ++ List.replicate t 3 ++ [4,4,5,6,6] ++ List.replicate t 6 ++ []

theorem next_0 (t : ℕ) : step 10 (read (word0 t)) = read (word1 t) := by
  apply image_of_words (s := ascending0 t) (by decide)
  · simp [List.mem_replicate]; omega
  · apply List.perm_iff_count.mpr
    intro d
    change (word0 t).count d = (ascending0 t).count d
    simp [word0,ascending0,List.count_cons,List.count_replicate,add_comm,add_left_comm,add_assoc]
  · simp [ascending0,List.pairwise_append,List.pairwise_cons,List.mem_replicate]; grind
  · simp [ascending0,word1,qappend,qreplicate]; ring

theorem next_1 (t : ℕ) : step 10 (read (word1 t)) = read (word2 t) := by
  apply image_of_words (s := ascending1 t) (by decide)
  · simp [List.mem_replicate]; omega
  · apply List.perm_iff_count.mpr
    intro d
    change (word1 t).count d = (ascending1 t).count d
    simp [word1,ascending1,List.count_cons,List.count_replicate,add_comm,add_left_comm,add_assoc]
  · simp [ascending1,List.pairwise_append,List.pairwise_cons,List.mem_replicate]; grind
  · simp [ascending1,word2,qappend,qreplicate]; ring

theorem next_2 (t : ℕ) : step 10 (read (word2 t)) = read (word3 t) := by
  apply image_of_words (s := ascending2 t) (by decide)
  · simp [List.mem_replicate]; omega
  · apply List.perm_iff_count.mpr
    intro d
    change (word2 t).count d = (ascending2 t).count d
    simp [word2,ascending2,List.count_cons,List.count_replicate,add_comm,add_left_comm,add_assoc]
  · simp [ascending2,List.pairwise_append,List.pairwise_cons,List.mem_replicate]; grind
  · simp [ascending2,word3,qappend,qreplicate]; ring

theorem next_3 (t : ℕ) : step 10 (read (word3 t)) = read (word4 t) := by
  apply image_of_words (s := ascending3 t) (by decide)
  · simp [List.mem_replicate]; omega
  · apply List.perm_iff_count.mpr
    intro d
    change (word3 t).count d = (ascending3 t).count d
    simp [word3,ascending3,List.count_cons,List.count_replicate,add_comm,add_left_comm,add_assoc]
  · simp [ascending3,List.pairwise_append,List.pairwise_cons,List.mem_replicate]; grind
  · simp [ascending3,word4,qappend,qreplicate]; ring

theorem next_4 (t : ℕ) : step 10 (read (word4 t)) = read (word5 t) := by
  apply image_of_words (s := ascending4 t) (by decide)
  · simp [List.mem_replicate]; omega
  · apply List.perm_iff_count.mpr
    intro d
    change (word4 t).count d = (ascending4 t).count d
    simp [word4,ascending4,List.count_cons,List.count_replicate,add_comm,add_left_comm,add_assoc]
  · simp [ascending4,List.pairwise_append,List.pairwise_cons,List.mem_replicate]; grind
  · simp [ascending4,word5,qappend,qreplicate]; ring

theorem next_5 (t : ℕ) : step 10 (read (word5 t)) = read (word6 t) := by
  apply image_of_words (s := ascending5 t) (by decide)
  · simp [List.mem_replicate]; omega
  · apply List.perm_iff_count.mpr
    intro d
    change (word5 t).count d = (ascending5 t).count d
    simp [word5,ascending5,List.count_cons,List.count_replicate,add_comm,add_left_comm,add_assoc]
  · simp [ascending5,List.pairwise_append,List.pairwise_cons,List.mem_replicate]; grind
  · simp [ascending5,word6,qappend,qreplicate]; ring

theorem next_6 (t : ℕ) : step 10 (read (word6 t)) = read (word0 t) := by
  apply image_of_words (s := ascending6 t) (by decide)
  · simp [List.mem_replicate]; omega
  · apply List.perm_iff_count.mpr
    intro d
    change (word6 t).count d = (ascending6 t).count d
    simp [word6,ascending6,List.count_cons,List.count_replicate,add_comm,add_left_comm,add_assoc]
  · simp [ascending6,List.pairwise_append,List.pairwise_cons,List.mem_replicate]; grind
  · simp [ascending6,word0,qappend,qreplicate]; ring


private theorem read_digits {a : ℕ} {w : List ℕ} (apos : 0<a)
    (valid : ∀ k ∈ a::w, k<10) : Nat.digits 10 (read (a::w))=(a::w).reverse := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro k hk
    exact valid k (List.mem_reverse.mp hk)
  · intro h
    simpa using (Nat.ne_of_gt apos)

theorem seven_exact (t : ℕ) : Function.minimalPeriod (step 10) (read (word0 t)) = 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply Function.minimalPeriod_eq_prime
  · change step 10 (step 10 (step 10 (step 10 (step 10 (step 10
      (step 10 (read (word0 t)))))))) = read (word0 t)
    rw [next_0,next_1,next_2,next_3,next_4,next_5,next_6]
  · intro fixed
    change step 10 (read (word0 t))=read (word0 t) at fixed
    rw [next_0] at fixed
    have d0 : Nat.digits 10 (read (word0 t))=(word0 t).reverse := by
      apply read_digits (by decide)
      simp [List.mem_replicate]; omega
    have d1 : Nat.digits 10 (read (word1 t))=(word1 t).reverse := by
      apply read_digits (by decide)
      simp [List.mem_replicate]; omega
    have e := congrArg (fun x => (Nat.digits 10 x).reverse.head?) fixed
    simp only [d0,d1,List.reverse_reverse] at e
    change (some 8 : Option ℕ)=some 4 at e
    contradiction

private def digitsFuel : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, x => if x=0 then [] else x%10 :: digitsFuel k (x/10)

private theorem digitsFuel_eq (k x : ℕ) (h : x < 10^k) :
    digitsFuel k x = Nat.digits 10 x := by
  induction k generalizing x with
  | zero =>
    have : x=0 := by simpa using h
    simp [this,digitsFuel]
  | succ k ih =>
    by_cases hx : x=0
    · simp [hx,digitsFuel]
    · rw [Nat.digits_eq_cons_digits_div (by decide) hx]
      simp only [digitsFuel,if_neg hx]
      congr 1
      exact ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h))

private def smallStep (x : ℕ) : ℕ :=
  if x < 10^12 then
    let sorted := (digitsFuel 12 x).insertionSort (· ≤ ·)
    Nat.ofDigits 10 sorted - Nat.ofDigits 10 sorted.reverse
  else step 10 x

private theorem smallStep_eq : smallStep = step 10 := by
  funext x
  by_cases h : x < 10^12
  · simp only [smallStep,if_pos h,digitsFuel_eq 12 x h,step,sortedDigits,List.mergeSort_eq_insertionSort]
  · simp only [smallStep,if_neg h]

-- The bounded digit extractor and insertion sort above reduce in the kernel.
-- The equality with the original unbounded map applies on all naturals.
private theorem first_return {p x : ℕ} (positive : 0<p) (closed : smallStep^[p] x=x)
    (early : ∀ j : Fin p, 0<j.val → smallStep^[j.val] x≠x) :
    Function.minimalPeriod (step 10) x=p := by
  rw [← smallStep_eq]
  have periodic : Function.IsPeriodicPt smallStep p x := closed
  have bound := periodic.minimalPeriod_le positive
  apply Nat.le_antisymm bound
  by_contra! less
  exact early ⟨_,less⟩ (periodic.minimalPeriod_pos positive) (Function.isPeriodicPt_minimalPeriod _ _)

section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem period_0 : Function.minimalPeriod (step 10) 0=1 :=
  first_return (by decide) (by decide) (by decide)

theorem period_53955 : Function.minimalPeriod (step 10) 53955=2 :=
  first_return (by decide) (by decide) (by decide)

theorem period_64308654 : Function.minimalPeriod (step 10) 64308654=3 :=
  first_return (by decide) (by decide) (by decide)

theorem period_61974 : Function.minimalPeriod (step 10) 61974=4 :=
  first_return (by decide) (by decide) (by decide)

theorem period_62964 : Function.minimalPeriod (step 10) 62964=4 :=
  first_return (by decide) (by decide) (by decide)

theorem period_86420987532 : Function.minimalPeriod (step 10) 86420987532=5 :=
  first_return (by decide) (by decide) (by decide)

theorem period_7509843 : Function.minimalPeriod (step 10) 7509843=8 :=
  first_return (by decide) (by decide) (by decide)

theorem period_76320987633 : Function.minimalPeriod (step 10) 76320987633=8 :=
  first_return (by decide) (by decide) (by decide)

theorem period_753098643 : Function.minimalPeriod (step 10) 753098643=14 :=
  first_return (by decide) (by decide) (by decide)

end

end DecimalCycles
