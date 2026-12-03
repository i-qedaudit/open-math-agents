import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! The nearest invisible lattice cube with two points on each edge.
Question 2 and Example 6.1 of Goodrich, Mbirika and Nielsen, arXiv:1805.03186.
Coordinates refer to the corner nearest the origin in the positive octant. -/
namespace InvisibleCubes

set_option maxRecDepth 10000

/-- All eight corners have a common coordinate divisor greater than one at that corner. -/
def Hidden (x y z : ℕ) : Prop :=
  ∀ i j k : Bool, 1 < Nat.gcd (Nat.gcd (x+i.toNat) (y+j.toNat)) (z+k.toNat)

instance (x y z : ℕ) : Decidable (Hidden x y z) :=
  inferInstanceAs (Decidable (∀ _ _ _ : Bool, _))

theorem nearest_is_hidden : Hidden 107184 196910 329120 := by decide

def squaredDistance (x y z : ℕ) : ℕ := x*x+y*y+z*z

theorem distance_of_witness : squaredDistance 107184 196910 329120 = 158581932356 := by decide

private def small : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,
   197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,
   311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,
   431,433,439,443,449,457,461,463,467,479]

/-- Trial division in increasing order. The fuel fallback is a complete overestimate. -/
private def trial : ℕ → ℕ → List ℕ → List ℕ
  | 0,n,_ => List.range (n+1)
  | _+1,n,[] => [n]
  | f+1,n,d::ds =>
    if n < d*d then [n]
    else if n%d = 0 then d :: trial f (n/d) (d::ds)
    else trial f n ds

private def factors (n : ℕ) := (trial 120 n small).eraseDups

private def pairs (l : List ℕ) : List ℕ :=
  l.flatMap fun p => (l.filter fun q => p < q).map (p * ·)

/-- A factor pair for each of two opposite faces. Their divisibility by consecutive
coordinates forces the two products to be coprime. -/
private def splits (l : List ℕ) : List (ℕ × ℕ) :=
  let products := pairs l
  products.flatMap fun a => (products.filter fun b => Nat.gcd a b == 1).map (a, ·)

private def limit : ℕ := 398223

/-- All positive y up to the search limit satisfying A ∣ y and B ∣ y+1.
Enumerating multiples of the larger modulus keeps both branches short. -/
private def residues (A B : ℕ) : List ℕ :=
  if B ≤ A then
    ((List.range (limit / A)).map fun k => (k+1)*A).filter fun y => (y+1)%B == 0
  else
    ((List.range ((limit+1) / B)).map fun k => (k+1)*B-1).filter fun y => y%A == 0

private def neighbors (s t : List ℕ) : List ℕ :=
  let u := splits t
  (splits s).flatMap fun (a,b) => u.flatMap fun (c,d) => residues (a*c) (b*d)

private def checkRow (x : ℕ) : Bool :=
  let s := factors x
  if s.length < 4 then true else
  let t := factors (x+1)
  if t.length < 4 then true else
  let ns := neighbors s t
  ns.all fun y => ns.all fun z =>
    decide (x ≤ y → y ≤ z → Hidden x y z → x=107184 ∧ y=196910 ∧ z=329120)

private def block (start count : ℕ) : Bool :=
  (List.range count).all fun i => checkRow (start+i)

private theorem small_complete {p : ℕ} (pp : p.Prime) (bound : p < 480) : p ∈ small := by
  have table : (List.range 480).all (fun n =>
      n < 2 || small.contains n || small.any fun q => 1 < q && q < n && n%q == 0) := by decide
  have cell := List.all_eq_true.mp table p (List.mem_range.mpr bound)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at cell
  rcases cell with (h|h)|⟨q,_,⟨q2,ql⟩,qd⟩
  · exact (pp.two_le.not_gt h).elim
  · exact h
  · have eq := (pp.dvd_iff_eq (by omega : q ≠ 1)).mp (Nat.dvd_of_mod_eq_zero qd)
    omega

private def Covers (n : ℕ) (s : List ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n → p*p ≤ n → p ∈ s

private theorem prime_when_small_missing {n : ℕ} (np : 0<n) (n1 : n≠1)
    (missing : ∀ p, p.Prime → p ∣ n → p*p ≤ n → False) : n.Prime := by
  by_contra h
  exact missing n.minFac (Nat.minFac_prime n1) (Nat.minFac_dvd n)
    (by simpa [pow_two] using Nat.minFac_sq_le_self np h)

private theorem trial_complete (f n : ℕ) (s : List ℕ) (p : ℕ)
    (np : 0 < n) (pp : p.Prime) (dv : p ∣ n) (ord : s.Pairwise (· ≤ ·))
    (cov : Covers n s) : p ∈ trial f n s := by
  induction f generalizing n s with
  | zero => exact List.mem_range.mpr (by have := Nat.le_of_dvd np dv; omega)
  | succ f ih =>
    have n1 : n ≠ 1 := fun h => pp.not_dvd_one (h ▸ dv)
    cases s with
    | nil =>
      have prime := prime_when_small_missing np n1 (fun q qp d h => by
        simpa using cov q qp d h)
      simpa [trial] using ((prime.dvd_iff_eq pp.ne_one).mp dv).symm
    | cons d ds =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
      have lower {q : ℕ} (hq : q ∈ d::ds) : d ≤ q := by
        rcases List.mem_cons.mp hq with rfl|h
        · rfl
        · exact first q h
      by_cases cut : n < d*d
      · have prime := prime_when_small_missing np n1 (fun q qp div sq => by
          have dq := lower (cov q qp div sq)
          exact (not_le_of_gt cut) ((Nat.mul_self_le_mul_self dq).trans sq))
        simpa [trial,cut] using ((prime.dvd_iff_eq pp.ne_one).mp dv).symm
      by_cases ok : n%d=0
      · have dn : d ∣ n := Nat.dvd_of_mod_eq_zero ok
        have dpos : 0 < d := by by_contra! h; simp_all
        have decomp := Nat.div_mul_cancel dn
        have step : p ∣ n/d ∨ p ∣ d := pp.dvd_mul.mp (decomp.symm ▸ dv)
        rw [trial,if_neg cut,if_pos ok]
        rcases step with rest|pd
        · apply List.mem_cons_of_mem
          apply ih (n/d) (d::ds) (Nat.div_pos (Nat.le_of_dvd np dn) dpos) rest ord
          intro q qp qd sq
          exact cov q qp (qd.trans (Nat.div_dvd_of_dvd dn)) (sq.trans (Nat.div_le_self ..))
        · have pld := Nat.le_of_dvd dpos pd
          have dlp := lower (cov p pp dv
            ((Nat.mul_self_le_mul_self pld).trans (Nat.le_of_not_gt cut)))
          simp [Nat.le_antisymm pld dlp]
      · rw [trial,if_neg cut,if_neg ok]
        apply ih _ _ np dv tail
        intro q qp div sq
        have mem := List.mem_cons.mp (cov q qp div sq)
        exact mem.resolve_left fun eq => ok (Nat.mod_eq_zero_of_dvd (eq ▸ div))

private theorem factor_complete {p n : ℕ} (pp : p.Prime) (np : 0<n) (b : n < 230400)
    (dv : p ∣ n) : p ∈ factors n := by
  apply List.mem_eraseDups.mpr
  apply trial_complete _ _ _ _ np pp dv (by decide : small.Pairwise (· ≤ ·))
  intro q qp _ sq
  apply small_complete qp
  by_contra! h
  have := Nat.mul_self_le_mul_self h
  omega

private theorem bits_eq {p u : ℕ} (pp : p.Prime) {i j : Bool}
    (a : p ∣ u+i.toNat) (b : p ∣ u+j.toNat) : i = j := by
  have never (h₀ : p ∣ u) (h₁ : p ∣ u+1) : False :=
    pp.not_dvd_one ((Nat.dvd_add_iff_right h₀).mpr h₁)
  cases i <;> cases j <;> simp_all

private theorem in_pairs {p q : ℕ} {l : List ℕ} (hp : p ∈ l) (hq : q ∈ l)
    (ne : p ≠ q) : p*q ∈ pairs l := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simpa⟩,rfl⟩⟩
  · exact List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simpa⟩,Nat.mul_comm ..⟩⟩

private theorem consecutive (u : ℕ) : u.Coprime (u+1) := Nat.coprime_self_add_right.mpr (by simp)

/-- Four corners of a face supply four distinct primes. The two pairs on opposite
edges give coprime products dividing consecutive values on the other axis. -/
private theorem face {u y z : ℕ} {s : List ℕ}
    (vis : ∀ j k : Bool, 1 < Nat.gcd (Nat.gcd u (y+j.toNat)) (z+k.toNat))
    (cover : ∀ p, p.Prime → p ∣ u → p ∈ s) :
    4 ≤ s.length ∧ ∃ a b, (a,b) ∈ splits s ∧ a ∣ u ∧ b ∣ u ∧ a ∣ y ∧ b ∣ y+1 := by
  let w (j k : Bool) := (Nat.gcd (Nat.gcd u (y+j.toNat)) (z+k.toNat)).minFac
  have info (j k : Bool) : (w j k).Prime ∧ w j k ∣ u ∧
      w j k ∣ y+j.toNat ∧ w j k ∣ z+k.toNat := by
    have dv := Nat.minFac_dvd (Nat.gcd (Nat.gcd u (y+j.toNat)) (z+k.toNat))
    have edge := dv.trans (Nat.gcd_dvd_left ..)
    exact ⟨Nat.minFac_prime (by have := vis j k; omega),edge.trans (Nat.gcd_dvd_left ..),
      edge.trans (Nat.gcd_dvd_right ..),dv.trans (Nat.gcd_dvd_right ..)⟩
  have inj : Function.Injective (fun a : Bool × Bool => w a.1 a.2) := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ eq
    change w j k = w j' k' at eq
    have J := bits_eq (info j k).1 (info j k).2.2.1 (eq ▸ (info j' k').2.2.1)
    have K := bits_eq (info j k).1 (info j k).2.2.2 (eq ▸ (info j' k').2.2.2)
    exact Prod.ext J K
  have mem (j k : Bool) := cover _ (info j k).1 (info j k).2.1
  constructor
  · have sub : (Finset.univ.image fun a : Bool × Bool => w a.1 a.2) ⊆ s.toFinset := by
      intro v hv
      obtain ⟨⟨j,k⟩,_,rfl⟩ := Finset.mem_image.mp hv
      exact List.mem_toFinset.mpr (mem j k)
    have count := (Finset.card_le_card sub).trans (List.toFinset_card_le s)
    simpa [Finset.card_image_of_injective _ inj] using count
  · let v (j : Bool) := w j false * w j true
    have line (j : Bool) : v j ∈ pairs s ∧ v j ∣ u ∧ v j ∣ y+j.toNat := by
      have ne : w j false ≠ w j true := fun h => by
        have := inj (a₁:=(j,false)) (a₂:=(j,true)) h
        simp at this
      have cp := (Nat.coprime_primes (info j false).1 (info j true).1).mpr ne
      exact ⟨in_pairs (mem j false) (mem j true) ne,
        cp.mul_dvd_of_dvd_of_dvd (info j false).2.1 (info j true).2.1,
        cp.mul_dvd_of_dvd_of_dvd (info j false).2.2.1 (info j true).2.2.1⟩
    have lo : v false ∣ y := by simpa using (line false).2.2
    have hi : v true ∣ y+1 := by simpa using (line true).2.2
    have cp := Nat.Coprime.of_dvd lo hi (consecutive y)
    refine ⟨_,_,?_,(line false).2.1,(line true).2.1,lo,hi⟩
    exact List.mem_flatMap.mpr ⟨_,(line false).1,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨(line true).1, by simpa using cp.gcd_eq_one⟩,rfl⟩⟩

private theorem residues_mem {A B y : ℕ} (yp : 0<y) (bound : y≤limit)
    (a : A ∣ y) (b : B ∣ y+1) : y ∈ residues A B := by
  have ap : 0<A := Nat.pos_of_dvd_of_pos a yp
  have bp : 0<B := Nat.pos_of_dvd_of_pos b (by omega)
  by_cases cmp : B ≤ A
  · rw [residues,if_pos cmp]
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨y/A-1,?_,?_⟩,by simpa using Nat.mod_eq_zero_of_dvd b⟩
    · have pos := Nat.div_pos (Nat.le_of_dvd yp a) ap
      have le := Nat.div_le_div_right (c:=A) bound
      exact List.mem_range.mpr (by omega)
    · have pos := Nat.div_pos (Nat.le_of_dvd yp a) ap
      rw [show y/A-1+1=y/A by omega,Nat.div_mul_cancel a]
  · rw [residues,if_neg cmp]
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(y+1)/B-1,?_,?_⟩,by simpa using Nat.mod_eq_zero_of_dvd a⟩
    · have pos := Nat.div_pos (Nat.le_of_dvd (by omega) b) bp
      have le := Nat.div_le_div_right (c:=B) (show y+1≤limit+1 by omega)
      exact List.mem_range.mpr (by omega)
    · have pos := Nat.div_pos (Nat.le_of_dvd (by omega) b) bp
      rw [show (y+1)/B-1+1=(y+1)/B by omega,Nat.div_mul_cancel b]
      omega

private theorem axis_neighbor {x y z : ℕ} (h : Hidden x y z) (xp : 0<x)
    (xb : x≤229914) (yp : 0<y) (yb : y≤limit) :
    4 ≤ (factors x).length ∧ 4 ≤ (factors (x+1)).length ∧
    y ∈ neighbors (factors x) (factors (x+1)) := by
  have first := face (u:=x) (y:=y) (z:=z)
    (fun j k => by simpa using h false j k)
    (fun p pp dv => factor_complete pp xp (by omega) dv)
  have next := face (u:=x+1) (y:=y) (z:=z)
    (fun j k => by simpa using h true j k)
    (fun p pp dv => factor_complete pp (by omega) (by omega) dv)
  obtain ⟨len₀,a,b,ab,ax,bx,ay,by'⟩ := first
  obtain ⟨len₁,c,d,cd,cx,dx,cy,dy⟩ := next
  refine ⟨len₀,len₁,List.mem_flatMap.mpr ⟨(a,b),ab,List.mem_flatMap.mpr ⟨(c,d),cd,?_⟩⟩⟩
  exact residues_mem yp yb
    ((Nat.Coprime.of_dvd ax cx (consecutive x)).mul_dvd_of_dvd_of_dvd ay cy)
    ((Nat.Coprime.of_dvd bx dx (consecutive x)).mul_dvd_of_dvd_of_dvd by' dy)

private theorem hidden_swap {x y z : ℕ} (h : Hidden x y z) : Hidden x z y := by
  intro i j k
  simpa only [Nat.gcd_assoc,Nat.gcd_left_comm,Nat.gcd_comm] using h i k j

private theorem row_sound {x y z : ℕ} (h : Hidden x y z) (xy : x≤y) (yz : y≤z)
    (xp : 0<x) (xb : x≤229914) (zb : z≤limit) (cert : checkRow x) :
    x=107184 ∧ y=196910 ∧ z=329120 := by
  have hy := axis_neighbor h xp xb (by omega) (yz.trans zb)
  have hz := axis_neighbor (hidden_swap h) xp xb (by omega) zb
  rw [checkRow,if_neg (by omega : ¬(factors x).length<4),
    if_neg (by omega : ¬(factors (x+1)).length<4)] at cert
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cert y hy.2.2) z hz.2.2) xy yz h

private def Good (lo hi : ℕ) : Prop := ∀ x, lo≤x → x<hi → checkRow x

private theorem good_block {lo count : ℕ} (h : block lo count) : Good lo (lo+count) := by
  intro x a b
  have hx := List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  simpa [show lo+(x-lo)=x by omega] using hx

private theorem good_join {lo mid hi : ℕ} (a : Good lo mid) (b : Good mid hi) : Good lo hi := by
  intro x le lt
  by_cases before : x < mid
  · exact a x le before
  · exact b x (by omega) lt


private def Span (depth start : ℕ) : Prop :=
  Good (start*113) ((start+2^depth)*113)

private theorem leaf {start : ℕ} (h : block (start*113) 113) : Span 0 start := by
  simpa [Span,Nat.add_mul] using good_block h

private theorem halves {depth start : ℕ} (a : Span depth start)
    (b : Span depth (start+2^depth)) : Span (depth+1) start := by
  have same : start+2^(depth+1) = start+2^depth+2^depth := by rw [pow_succ]; omega
  unfold Span at *
  rw [same]
  exact good_join a b

/- The finite part covers 2^11 blocks of 113 first coordinates. Each leaf uses
kernel reduction. Separate declarations keep memory bounded during the check. -/
section
set_option maxHeartbeats 30000000
private theorem rows0 : Span 6 0 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows1 : Span 6 64 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows2 : Span 6 128 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows3 : Span 6 192 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows4 : Span 6 256 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows5 : Span 6 320 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows6 : Span 6 384 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows7 : Span 6 448 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows8 : Span 6 512 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows9 : Span 6 576 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows10 : Span 6 640 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows11 : Span 6 704 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows12 : Span 6 768 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows13 : Span 6 832 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows14 : Span 6 896 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows15 : Span 6 960 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows16 : Span 6 1024 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows17 : Span 6 1088 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows18 : Span 6 1152 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows19 : Span 6 1216 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows20 : Span 6 1280 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows21 : Span 6 1344 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows22 : Span 6 1408 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows23 : Span 6 1472 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows24 : Span 6 1536 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows25 : Span 6 1600 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows26 : Span 6 1664 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows27 : Span 6 1728 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows28 : Span 6 1792 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows29 : Span 6 1856 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows30 : Span 6 1920 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem rows31 : Span 6 1984 := by
  iterate 6 (all_goals apply halves)
  all_goals as_aux_lemma => apply leaf; decide +kernel

private theorem all_rows : Span 11 0 := by
  iterate 5 (all_goals apply halves)
  all_goals first
    | exact rows0
    | exact rows1
    | exact rows2
    | exact rows3
    | exact rows4
    | exact rows5
    | exact rows6
    | exact rows7
    | exact rows8
    | exact rows9
    | exact rows10
    | exact rows11
    | exact rows12
    | exact rows13
    | exact rows14
    | exact rows15
    | exact rows16
    | exact rows17
    | exact rows18
    | exact rows19
    | exact rows20
    | exact rows21
    | exact rows22
    | exact rows23
    | exact rows24
    | exact rows25
    | exact rows26
    | exact rows27
    | exact rows28
    | exact rows29
    | exact rows30
    | exact rows31

end

/-- In the closed ball through the displayed cube there is just one hidden cube
whose three lower coordinates are in increasing order. -/
theorem unique_sorted {x y z : ℕ} (h : Hidden x y z) (xy : x ≤ y) (yz : y ≤ z)
    (near : squaredDistance x y z ≤ 158581932356) :
    x=107184 ∧ y=196910 ∧ z=329120 := by
  have xp : 0<x := by
    by_contra! zero
    have := h true false false
    simp [show x=0 by omega] at this
  have xb : x≤229914 := by
    by_contra! far
    have yy := Nat.mul_self_le_mul_self xy
    have zz := Nat.mul_self_le_mul_self (xy.trans yz)
    have xx := Nat.mul_self_le_mul_self (show 229915≤x by omega)
    unfold squaredDistance at near
    omega
  have zb : z≤limit := by
    by_contra! far
    have zz := Nat.mul_self_le_mul_self (show 398224≤z by unfold limit at far; omega)
    unfold squaredDistance at near
    omega
  exact row_sound h xy yz xp xb zb (all_rows x (Nat.zero_le x) (by change x<231424; omega))

private theorem hidden_swap_first {x y z : ℕ} (h : Hidden x y z) : Hidden y x z := by
  intro i j k
  simpa only [Nat.gcd_comm] using h j i k

private def Classified (x y z : ℕ) : Prop :=
  Hidden x y z → squaredDistance x y z ≤ 158581932356 →
    [x,y,z].Perm [107184,196910,329120]

private theorem classified_first {x y z : ℕ} (h : Classified y x z) : Classified x y z := by
  intro cube near
  apply (List.Perm.swap y x [z]).trans
  apply h (hidden_swap_first cube)
  simpa only [squaredDistance,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using near

private theorem classified_last {x y z : ℕ} (h : Classified x z y) : Classified x y z := by
  intro cube near
  apply ((List.Perm.swap z y []).cons x).trans
  apply h (hidden_swap cube)
  simpa only [squaredDistance,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using near

private theorem classified_sorted {x y z : ℕ} (xy : x≤y) (yz : y≤z) : Classified x y z := by
  intro cube near
  obtain ⟨rfl,rfl,rfl⟩ := unique_sorted cube xy yz near
  rfl

/-- Up to permuting axes, every hidden cube at most this far from the origin
has the indicated lower corner. -/
theorem unique_up_to_permutation {x y z : ℕ} :
    Hidden x y z → squaredDistance x y z ≤ 158581932356 →
    [x,y,z].Perm [107184,196910,329120] := by
  rcases le_total x y with xy|yx
  · rcases le_total y z with yz|zy
    · exact classified_sorted xy yz
    · rcases le_total x z with xz|zx
      · exact classified_last (classified_sorted xz zy)
      · exact classified_last (classified_first (classified_sorted zx xy))
  · rcases le_total x z with xz|zx
    · exact classified_first (classified_sorted yx xz)
    · rcases le_total y z with yz|zy
      · exact classified_first (classified_last (classified_sorted yz zx))
      · exact classified_first (classified_last (classified_first (classified_sorted zy yx)))

theorem minimum_squared_distance {x y z : ℕ} (h : Hidden x y z) :
    158581932356 ≤ squaredDistance x y z := by
  by_contra! near
  have p := unique_up_to_permutation h near.le
  have eq := (p.map (fun n => n*n)).sum_eq
  have dist : squaredDistance x y z = 158581932356 := by
    simpa [squaredDistance,Nat.add_assoc] using eq
  omega

/-- In the full integer lattice the coordinates on an axis can be reflected. -/
def IntegerHidden (a b c : ℤ) : Prop :=
  ∀ i j k : Bool, 1 < Nat.gcd (Nat.gcd (a+i.toNat).natAbs (b+j.toNat).natAbs) (c+k.toNat).natAbs

/-- Absolute value of the endpoint nearest the origin on one axis. -/
def nearCoord (a : ℤ) : ℕ := min a.natAbs (a+1).natAbs

private theorem axis_reflection (a : ℤ) (i : Bool) :
    ∃ j : Bool, nearCoord a+i.toNat = (a+j.toNat).natAbs := by
  cases a with
  | ofNat n =>
    refine ⟨i,?_⟩
    have next : ((n:ℤ)+1).natAbs = n+1 := rfl
    cases i <;> simp [nearCoord,Int.ofNat_eq_natCast,next]
  | negSucc n =>
    refine ⟨!i,?_⟩
    have next : (Int.negSucc n+1).natAbs = n := by cases n <;> rfl
    cases i <;> simp [nearCoord,next,Int.natAbs_negSucc]

private theorem reflected {a b c : ℤ} (h : IntegerHidden a b c) :
    Hidden (nearCoord a) (nearCoord b) (nearCoord c) := by
  intro i j k
  obtain ⟨ii,hi⟩ := axis_reflection a i
  obtain ⟨jj,hj⟩ := axis_reflection b j
  obtain ⟨kk,hk⟩ := axis_reflection c k
  rw [hi,hj,hk]
  exact h ii jj kk

/-- The same sharp lower bound holds in every octant, measuring to the closest
corner of the cube. -/
theorem integer_minimum {a b c : ℤ} (h : IntegerHidden a b c) :
    158581932356 ≤ squaredDistance (nearCoord a) (nearCoord b) (nearCoord c) :=
  minimum_squared_distance (reflected h)

theorem integer_uniqueness {a b c : ℤ} (h : IntegerHidden a b c)
    (near : squaredDistance (nearCoord a) (nearCoord b) (nearCoord c) ≤ 158581932356) :
    [nearCoord a,nearCoord b,nearCoord c].Perm [107184,196910,329120] :=
  unique_up_to_permutation (reflected h) near

theorem integer_witness : IntegerHidden 107184 196910 329120 := by
  intro i j k
  cases i <;> cases j <;> cases k <;> decide

/-- Comparison with the lower corner of Example 6.1 in the cited paper. -/
theorem comparison_with_example :
    38^2 * squaredDistance 107184 196910 329120 <
      squaredDistance 9126194 8286564 8822099 := by decide

end InvisibleCubes
