import Mathlib

namespace DecimalColumns

structure Col where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Fintype, Repr

def zero : Col := ⟨false, false, false, false⟩
def first : Col := ⟨true, false, false, true⟩
def rest : Col := ⟨false, false, true, true⟩

def row (f : Col → Bool) : List Col → ℕ
  | [] => 0
  | c :: w => (f c).toNat + 10 * row f w

def Word : ℕ → ℕ → Prop
  | 0, x => x = 0
  | h + 1, x => x % 10 ≤ 1 ∧ Word h (x / 10)

def Binary (n : ℕ) : Prop := ∀ d ∈ Nat.digits 10 n, d = 0 ∨ d = 1

theorem word_of_binary {h x : ℕ} (hb : Binary x) (hx : x < 10 ^ h) : Word h x := by
  induction h generalizing x with
  | zero => exact (show x = 0 by simpa using hx)
  | succ h ih =>
    by_cases he : x = 0
    · subst x
      exact ⟨by decide, ih (by simp [Binary]) (by positivity)⟩
    have hd := Nat.digits_eq_cons_digits_div (b := 10) (by decide) he
    have hb' : ∀ d ∈ x % 10 :: Nat.digits 10 (x / 10), d = 0 ∨ d = 1 := by
      rw [← hd]; exact hb
    refine ⟨?_, ih (fun d hmem => hb' _ (List.mem_cons_of_mem _ hmem)) ?_⟩
    · have := hb' _ List.mem_cons_self; omega
    · rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hx

theorem binary_of_word {h x : ℕ} (hx : Word h x) : Binary x := by
  induction h generalizing x with
  | zero => change x = 0 at hx; subst x; simp [Binary]
  | succ h ih =>
    intro d hd
    by_cases hz : x = 0
    · simp_all
    rw [Nat.digits_eq_cons_digits_div (by decide) hz, List.mem_cons] at hd
    rcases hd with rfl | hd
    · have := hx.1; omega
    · exact ih hx.2 _ hd

theorem small_digit (d x : ℕ) (hd : d ≤ 1) :
    (d + 10*x) % 10 = d ∧ (d + 10*x)/10 = x := by omega

theorem combine {h k a b : ℕ} (ha : Word h a) (hb : Word k b) :
    Word (h+k) (a + 10^h * b) := by
  induction h generalizing a with
  | zero => change a = 0 at ha; simpa [ha] using hb
  | succ h ih =>
    have ht := ih ha.2
    have he : a + 10^(h+1)*b = a%10 + 10*(a/10 + 10^h*b) := by
      rw [pow_succ]; have := Nat.mod_add_div a 10; linear_combination this.symm
    rw [he, Nat.succ_add]
    have hp := small_digit _ (a/10+10^h*b) ha.1
    exact ⟨by simpa only [hp.1] using ha.1, by simpa only [hp.2] using ht⟩

theorem split {h k x : ℕ} (hx : Word (h+k) x) :
    ∃ a b, Word h a ∧ Word k b ∧ x = a + 10^h*b := by
  induction h generalizing x with
  | zero => exact ⟨0,x,rfl,by simpa using hx,by simp⟩
  | succ h ih =>
    rw [Nat.succ_add] at hx
    obtain ⟨a,b,ha,hb,he⟩ := ih hx.2
    have hd := small_digit _ a hx.1
    refine ⟨x%10+10*a,b,⟨by simpa only [hd.1] using hx.1,by simpa only [hd.2] using ha⟩,hb,?_⟩
    calc
      x = x%10+10*(x/10) := (Nat.mod_add_div x 10).symm
      _ = _ := by rw [he,pow_succ]; ring

theorem of_rows {h a b c d : ℕ} (ha : Word h a) (hb : Word h b)
    (hc : Word h c) (hd : Word h d) :
    ∃ w, w.length = h ∧ row Col.a w = a ∧ row Col.b w = b ∧
      row Col.c w = c ∧ row Col.d w = d := by
  induction h generalizing a b c d with
  | zero => exact ⟨[],rfl,ha.symm,hb.symm,hc.symm,hd.symm⟩
  | succ h ih =>
    obtain ⟨w,hlen,wa,wb,wc,wd⟩ := ih ha.2 hb.2 hc.2 hd.2
    let bit (x : ℕ) := decide (x%10=1)
    have val (x : ℕ) (hx : x%10 ≤ 1) : (bit x).toNat = x%10 := by
      by_cases h1 : x%10=1
      · simp [bit,h1]
      · have h0 : x%10=0 := by omega
        simp [bit,h0]
    let p : Col := ⟨bit a,bit b,bit c,bit d⟩
    exact ⟨p::w,by simp [hlen],by simp [row,p,val _ ha.1,wa,Nat.mod_add_div],
      by simp [row,p,val _ hb.1,wb,Nat.mod_add_div],
      by simp [row,p,val _ hc.1,wc,Nat.mod_add_div],
      by simp [row,p,val _ hd.1,wd,Nat.mod_add_div]⟩

def value (B : ℕ) (w : List Col) : ℕ :=
  row Col.a w + B*(row Col.b w + B*(row Col.c w + B*row Col.d w))

theorem represent {h x : ℕ} (hb : Binary x) (hx : x < (10^h)^4) :
    ∃ w, w.length = h ∧ value (10^h) w = x := by
  have hn : x < 10^(h+(h+(h+h))) := by simpa only [pow_add] using
    (show x < 10^h*(10^h*(10^h*10^h)) by simpa [pow_succ,mul_assoc] using hx)
  obtain ⟨a,y,ha,hy,hxy⟩ := split (word_of_binary hb hn)
  obtain ⟨b,z,hb,hz,hyz⟩ := split hy
  obtain ⟨c,d,hc,hd,hzcd⟩ := split hz
  obtain ⟨w,hw,wa,wb,wc,wd⟩ := of_rows ha hb hc hd
  exact ⟨w,hw,by simp [value,wa,wb,wc,wd,hxy,hyz,hzcd]⟩

theorem row_word (f : Col → Bool) (w : List Col) : Word w.length (row f w) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    have hb : (f p).toNat ≤ 1 := by cases f p <;> decide
    have he := small_digit _ (row f w) hb
    exact ⟨by simpa only [row,he.1] using hb, by simpa only [row,he.2] using ih⟩

theorem value_binary (w : List Col) : Binary (value (10^w.length) w) :=
  binary_of_word (combine (row_word Col.a w) (combine (row_word Col.b w)
    (combine (row_word Col.c w) (row_word Col.d w))))

end DecimalColumns
