import PrimeSource

/-!
# Finite divisor tests for an unrestricted pair of prime indices

A successful test enumerates divisors of five small factors of the resultant.
The extent of the test is a bound on the later gap.
-/

namespace PrimeRatios.Certificate

open OMA.S_oeis_a263399

def divisors (n : ℕ) : List ℕ :=
  (List.range (n+1)).filter (fun d => decide (0 < d ∧ d ∣ n))

def allProducts (testValue : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], acc => testValue acc
  | n::ns, acc => (divisors n).all (fun x => allProducts testValue ns (acc*x))

theorem allProducts_sound (testValue : ℕ → Bool) (ns : List ℕ)
    (hn : ∀ n ∈ ns, 0 < n) {s acc : ℕ} (hd : s ∣ ns.prod)
    (checked : allProducts testValue ns acc = true) : testValue (acc*s) = true := by
  induction ns generalizing s acc with
  | nil =>
    have hs := Nat.dvd_one.mp hd
    simpa [hs, allProducts] using checked
  | cons n ns ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
    have hp := hn n List.mem_cons_self
    have hxpos := Nat.pos_of_dvd_of_pos hx hp
    have hxle := Nat.le_of_dvd hp hx
    have hm : x ∈ divisors n := List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hxpos,hx⟩⟩
    have hinner := List.all_eq_true.mp checked x hm
    simpa [Nat.mul_assoc] using ih (fun b hb => hn _ (List.mem_cons_of_mem n hb)) hy hinner

def adjacent (p : ℤ) (h : ℕ) : Bool :=
  decide p.toNat.Prime && decide (p.toNat+h).Prime &&
    (List.range (h-1)).all (fun j => !decide (p.toNat+j+1).Prime)

theorem adjacent_pr {m h : ℕ} (hm : 0 < m) (hh : pr m+(h : ℤ) = pr (m+1)) :
    adjacent (pr m) h = true := by
  have he : primeAt (m-1)+h = primeAt m := by
    rw [pr_succ, pr_at m] at hh
    exact_mod_cast hh
  have hm1 : m-1+1=m := by omega
  rw [pr_at m]
  simp only [adjacent, Int.toNat_natCast, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨primeAt_prime _, he ▸ primeAt_prime _⟩, List.all_eq_true.mpr ?_⟩
  intro j hj
  have hji := List.mem_range.mp hj
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  intro hp
  have hlt : primeAt (m-1)+j+1 < primeAt ((m-1)+1) := by rw [hm1]; omega
  have hle : primeAt (m-1)+j+1 ≤ primeAt (m-1) := Nat.le_nth_of_lt_nth_succ hlt hp
  omega

def good (p q k : ℤ) : Prop := p=11 ∧ q=31 ∧ k= -9
instance (p q k : ℤ) : Decidable (good p q k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def endpoints (p q k : ℤ) (h H : ℕ) : Bool :=
  if 2 ≤ p ∧ p+(h:ℤ) ≤ q ∧ -2*p < k ∧ k ≤ 2*p ∧
      (k+(p+h)^2)*(k+q^2) = (k+(q+H)^2)*(k+p^2) ∧
      adjacent p h = true ∧ adjacent q H = true then decide (good p q k) else true

def test (u v : ℕ) (d : ℤ) (s : ℕ) : Bool :=
  let U := (u:ℤ)
  let V := (v:ℤ)
  let C := V^2-U^2
  let ax := V*d+U*s
  let bx := U*d+V*s
  let a := ax/C
  let b := bx/C
  let num := -d*(a*b-U*V)
  let k := num/(s:ℤ)
  if a*C=ax ∧ b*C=bx ∧ k*s=num then endpoints (a-U) (b-V) k (2*u) (2*v) else true

def factors (u v : ℕ) (d : ℤ) : List ℕ :=
  let C : ℤ := (v:ℤ)^2-(u:ℤ)^2
  [u,v,d.natAbs,(C-d).natAbs,(C+d).natAbs]

def triple (u v : ℕ) (d : ℤ) : Bool :=
  if d ≠ 0 ∧ |d| < (v:ℤ)^2-(u:ℤ)^2 then
allProducts (test u v d) (factors u v d) 1
  else true

def pair (u v : ℕ) : Bool :=
  (List.range (4*v)).all (fun i => triple u v ((i:ℤ)-2*v))

def row (v : ℕ) : Bool :=
  (List.range v).all (fun u => u == 0 || pair u v)

def firstTwo (G : ℕ) : Bool :=
  (List.range (2*G+1)).all (fun H =>
    (List.range (4*H)).all (fun q =>
      (List.range 8).all (fun i => endpoints 2 q ((i:ℤ)-3) 1 H)))

end PrimeRatios.Certificate
