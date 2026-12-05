import Mathlib

namespace PinnedReversal

def heightFactor (q h : ℕ) := (h+q).descFactorial q

/-- A word is in the order in which its derivative steps are performed. -/
def wordWeight (q : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], h, t => if h=t then 1 else 0
  | e::w, h, t => if q≤h+e then heightFactor q (h+e-q)*wordWeight q w (h+e-q) t else 0

def reverseComplement (q : ℕ) (w : List ℕ) := (w.map (fun e => 2*q-e)).reverse

theorem word_snoc (q e : ℕ) (w : List ℕ) (h t : ℕ) :
    wordWeight q (w++[e]) h t = if e≤t+q then wordWeight q w h (t+q-e)*heightFactor q t else 0 := by
  induction w generalizing h with
  | nil =>
    by_cases hh : h+e=t+q
    · have hq : q≤h+e := by omega
      have ht : h+e-q=t := by omega
      have he : e≤t+q := by omega
      have hi : h=t+q-e := by omega
      simp only [List.nil_append,wordWeight,if_pos hq,ht,if_true,mul_one,if_pos he,if_pos hi,one_mul]
    · have hl : wordWeight q [e] h t=0 := by
        by_cases hq : q≤h+e
        · simp [wordWeight,hq,show h+e-q≠t by omega]
        · simp [wordWeight,hq]
      rw [List.nil_append,hl]
      by_cases he : e≤t+q
      · simp [wordWeight,he,show h≠t+q-e by omega]
      · simp [he]
  | cons a w ih =>
    simp only [List.cons_append,wordWeight,ih]
    by_cases ha : q≤h+a <;> by_cases he : e≤t+q <;> simp [ha,he,mul_assoc]

theorem reverse_balance (q : ℕ) (w : List ℕ) (hw : ∀ e ∈ w, e≤2*q) (h t : ℕ) :
    wordWeight q w h t*heightFactor q h=wordWeight q (reverseComplement q w) t h*heightFactor q t := by
  induction w generalizing h t with
  | nil => by_cases he : h=t <;> simp [reverseComplement,wordWeight,he,Ne.symm]
  | cons e w ih =>
    have he := hw e List.mem_cons_self
    have ht := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
    rw [show reverseComplement q (e::w)=reverseComplement q w++[2*q-e] by simp [reverseComplement],word_snoc,wordWeight]
    by_cases hb : q≤h+e
    · have hc : 2*q-e≤h+q := by omega
      have hr : h+q-(2*q-e)=h+e-q := by omega
      rw [if_pos hb,if_pos hc,hr]
      have hi := ht (h+e-q) t
      calc
        _ = (wordWeight q w (h+e-q) t*heightFactor q (h+e-q))*heightFactor q h := by ac_rfl
        _ = _ := by rw [hi]; ac_rfl
    · rw [if_neg hb,if_neg (by omega),zero_mul,zero_mul]

theorem closed_reverse (q : ℕ) (w : List ℕ) (hw : ∀ e ∈ w, e≤2*q) :
    wordWeight q w 0 0=wordWeight q (reverseComplement q w) 0 0 := by
  have h := reverse_balance q w hw 0 0
  have hp : 0<heightFactor q 0 := by simp [heightFactor,Nat.descFactorial_self,Nat.factorial_pos]
  exact Nat.eq_of_mul_eq_mul_right hp h

theorem reflect_twice (q : ℕ) (w : List ℕ) (hw : ∀ e ∈ w, e≤2*q) :
    reverseComplement q (reverseComplement q w)=w := by
  simp only [reverseComplement,List.map_reverse,List.reverse_reverse,List.map_map]
  calc
    _ = w.map id := List.map_congr_left fun e he => by
      have := hw e he
      simp only [Function.comp_apply,id_eq]
      omega
    _ = _ := List.map_id w

end PinnedReversal
