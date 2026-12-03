import OMAStatements.S_oeis_a401688
import FormalConjectures.Wikipedia.Dickson
import Mathlib

/-!
# Dickson's conjecture and residue words of consecutive primes

A finite word of reduced residue classes modulo a positive integer can
be realized by infinitely many strings of consecutive primes, assuming
Dickson's conjecture. This conditional implication is discussed by Cheuk
Fung Lau in *Residue Class Patterns of Consecutive Primes*
(https://arxiv.org/abs/2409.12819). The alternating word specializes to
Lava's conjecture (https://oeis.org/A401688).

The proof assigns a fresh prime divisor to every unused position in a
finite interval and checks the remaining linear forms against the exact
Dickson statement in the pinned Formal Conjectures library. Dirichlet's
theorem supplies ordered offsets in arbitrary reduced residue classes.
Dickson's conjecture appears as an explicit hypothesis. The congruence
cover and the enumeration of the consecutive primes are unconditional.

Formalization: @i-qedaudit
-/

namespace PrimePatterns
open Polynomial Finset

/-- Extend a progression by one Chinese remainder condition per unused offset. -/
theorem isolate (M B : ℕ) (s miss : Finset ℕ) (hM : 0 < M)
    (hs : ∀ x ∈ s, x ≤ B ∧ x.Coprime M)
    (hm : ∀ y ∈ miss, y ≤ B ∧ y ∉ s) :
    ∃ A C : ℕ, 0 < A ∧ M ∣ A ∧ M ∣ C ∧
      (∀ x ∈ s, (C+x).Coprime A) ∧
      ∀ y ∈ miss, ∃ q : ℕ, q.Prime ∧ q ∣ A ∧ q ∣ C+y := by
  classical
  induction miss using Finset.induction_on with
  | empty =>
    refine ⟨M,0,hM,dvd_rfl,dvd_zero _,?_,by simp⟩
    simpa using fun x hx ↦ (hs x hx).2
  | @insert y u hy ih =>
    obtain ⟨A,C,hA,hMA,hMC,units,cover⟩ := ih fun z hz ↦ hm z (mem_insert_of_mem hz)
    have yy := hm y (mem_insert_self y u)
    obtain ⟨q, hqbig, hq⟩ := Nat.exists_infinite_primes (max A B+1)
    have qa : A < q := by omega
    have qb : B < q := by omega
    have aq : A.Coprime q := (hq.coprime_iff_not_dvd.mpr fun h ↦ qa.not_ge (Nat.le_of_dvd hA h)).symm
    obtain ⟨D,dA,dq⟩ := Nat.chineseRemainder aq C (q-y)
    have zy : q ∣ D+y := by
      apply ((dq.add_right y).dvd_iff (dvd_refl q)).2
      rw [Nat.sub_add_cancel (by omega)]
    refine ⟨A*q,D,Nat.mul_pos hA hq.pos,dvd_mul_of_dvd_left hMA q,
      (dA.dvd_iff hMA).2 hMC,?_,?_⟩
    · intro x hx
      apply Nat.coprime_mul_iff_right.mpr
      constructor
      · exact ((dA.add_right x).gcd_eq).trans (units x hx)
      · apply Nat.Coprime.symm
        apply hq.coprime_iff_not_dvd.mpr
        intro h
        have eqm : D+x ≡ D+y [MOD q] :=
          (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr zy).symm
        have eq := (Nat.ModEq.add_left_cancel' D eqm).eq_of_lt_of_lt
          (lt_of_le_of_lt (hs x hx).1 qb) (lt_of_le_of_lt yy.1 qb)
        exact yy.2 (eq ▸ hx)
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨q,hq,dvd_mul_left q A,zy⟩
      · obtain ⟨p,hp,pa,pc⟩ := cover z hz
        exact ⟨p,hp,dvd_mul_of_dvd_left pa q,((dA.add_right z).dvd_iff pa).2 pc⟩

/-- Choose increasing offsets alternating between 1 and -1 modulo M. -/
theorem offsets (M : ℕ) (hM : 1 < M) : ∃ f : ℕ → ℕ, StrictMono f ∧
    (∀ j, (f j).Coprime M) ∧ ∀ j, M ∣ f j + f (j+1) := by
  let r := fun j : ℕ ↦ if j%2=0 then 1 else M-1
  let f := fun j : ℕ ↦ M*(2*j+1)+r j
  have small (j) : r j ≤ M := by dsimp [r]; split <;> omega
  have next (j) : r j + r (j+1)=M := by
    dsimp [r]
    split <;> split <;> omega
  refine ⟨f,strictMono_nat_of_lt_succ ?_,?_,?_⟩
  · intro j
    have e : M*(2*(j+1)+1)=M*(2*j+1)+2*M := by ring
    dsimp [f]
    rw [e]
    have := small j
    omega
  · intro j
    dsimp [f]
    rw [Nat.coprime_mul_left_add_left]
    dsimp [r]
    split
    · simp
    · have e : M-1+1=M := by omega
      conv_rhs => rw [←e]
      simp
  · intro j
    refine ⟨(2*j+1)+(2*(j+1)+1)+1,?_⟩
    calc
      f j+f (j+1)=M*(2*j+1)+M*(2*(j+1)+1)+(r j+r (j+1)) := by dsimp [f]; ring
      _ = _ := by rw [next]; ring

/-- An increasing list containing exactly the primes in its interval has consecutive prime indices. -/
theorem nth_block (k : ℕ) (hk : 0<k) (w : ℕ → ℕ) (hw : StrictMono w)
    (points : ∀ j<k,(w j).Prime)
    (complete : ∀ z, w 0 ≤ z → z ≤ w (k-1) → z.Prime → ∃ j<k,z=w j) :
    ∀ j<k,Nat.nth Nat.Prime (Nat.count Nat.Prime (w 0)+j)=w j := by
  let i := Nat.count Nat.Prime (w 0)
  have mon := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  change ∀ j<k,Nat.nth Nat.Prime (i+j)=w j
  intro j
  induction j with
  | zero => simpa [i] using fun _ : 0 < k ↦ Nat.nth_count (points 0 hk)
  | succ j ih =>
    intro hj
    have prev := ih (by omega)
    have next := Nat.nth_count (points (j+1) hj)
    have idx : i+j < Nat.count Nat.Prime (w (j+1)) :=
      mon.lt_iff_lt.mp (by rw [prev,next]; exact hw (by omega))
    have upper : Nat.nth Nat.Prime (i+(j+1)) ≤ w (j+1) := by
      rw [←next]; exact mon.monotone (by omega)
    have lower : w j < Nat.nth Nat.Prime (i+(j+1)) := by
      rw [←prev]; exact mon (by omega)
    obtain ⟨a,ha,eq⟩ := complete _ ((hw.monotone (Nat.zero_le j)).trans lower.le)
      (upper.trans (hw.monotone (by omega))) (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)
    have ja : j<a := hw.lt_iff_lt.mp (eq ▸ lower)
    exact upper.antisymm (eq ▸ hw.monotone (by omega))

def PrimesOnForms : Prop := ∀ (s : Finset ℕ) (A C : ℕ), 0 < A → s.card.factorial ∣ A →
  (∀ x ∈ s,(C+x).Coprime A) → ∀ B : ℕ, ∃ n > B, ∀ x ∈ s,(A*n+C+x).Prime

def Covering : Prop := ∀ (M B : ℕ) (s u : Finset ℕ), 0 < M →
  (∀ x ∈ s,x ≤ B ∧ x.Coprime M) → (∀ y ∈ u,y ≤ B ∧ y ∉ s) →
  ∃ A C : ℕ, 0 < A ∧ M ∣ A ∧ M ∣ C ∧ (∀ x ∈ s,(C+x).Coprime A) ∧
    ∀ y ∈ u,∃ q : ℕ,q.Prime ∧ q ∣ A ∧ q ∣ C+y

theorem covering_holds : Covering := isolate

/-- Place all selected prime offsets in one block, with no additional primes between them. -/
theorem place_offsets (hp : PrimesOnForms) (hc : Covering) (M k L : ℕ)
    (hM : 0 < M) (kM : k.factorial ∣ M) (hk : 0 < k) (f : ℕ → ℕ)
    (hf : StrictMono f) (units : ∀ j,(f j).Coprime M) :
    ∃ i b : ℕ, L < Nat.nth Nat.Prime i ∧ M ∣ b ∧
      ∀ j < k, Nat.nth Nat.Prime (i+j)=b+f j := by
  classical
  let s := (range k).image f
  let T := f (k-1)
  let u := range (T+1) \ s
  have fs j (hj : j < k) : f j ∈ s := mem_image_of_mem _ (mem_range.mpr hj)
  have hs : ∀ x ∈ s,x ≤ T ∧ x.Coprime M := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ⟨hf.monotone (by have := mem_range.mp hj; omega),units j⟩
  have hu : ∀ y ∈ u,y ≤ T ∧ y∉s := by
    intro y hy
    obtain ⟨hy,hno⟩ := mem_sdiff.mp hy
    exact ⟨by have := mem_range.mp hy; omega,hno⟩
  obtain ⟨A,C,hA,MA,MC,cop,kill⟩ := hc M T s u (by omega) hs hu
  have sk : s.card ≤ k := (card_image_le).trans_eq (card_range k)
  obtain ⟨n,hn,pr⟩ := hp s A C hA ((Nat.factorial_dvd_factorial sk).trans (kM.trans MA))
    cop (max L 1)
  let w := fun j ↦ A*n+C+f j
  have hw : StrictMono w := fun _ _ h ↦ Nat.add_lt_add_left (hf h) _
  have hprime : ∀ j < k,(w j).Prime := fun j hj ↦ pr _ (fs j hj)
  have An : A < A*n := by
    have h := Nat.mul_le_mul_left A (show 2 ≤ n by omega)
    omega
  have nA : n ≤ A*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ A by omega)
  have exacts := nth_block k (by omega) w hw hprime (by
    intro z left right hz
    let y := z-(A*n+C)
    have e : z=A*n+C+y := by dsimp [w] at left; dsimp [y]; omega
    have small : y ≤ T := by dsimp [w] at right; change _ ≤ A*n+C+T at right; omega
    by_cases hy : y∈s
    · obtain ⟨j,hj,fy⟩ := mem_image.mp hy
      exact ⟨j,mem_range.mp hj,by change z=A*n+C+f j; rw [fy]; exact e⟩
    · have uy : y∈u := mem_sdiff.mpr ⟨mem_range.mpr (by omega),hy⟩
      obtain ⟨q,hq,qA,qy⟩ := kill y uy
      have dz : q ∣ z := by rw [e,Nat.add_assoc]; exact dvd_add (dvd_mul_of_dvd_left qA n) qy
      have eq := (Nat.dvd_prime hz).mp dz
      have qle := Nat.le_of_dvd hA qA
      have neq := hq.ne_one
      omega)
  let i := Nat.count Nat.Prime (w 0)
  refine ⟨i,A*n+C,?_,dvd_add (dvd_mul_of_dvd_left MA n) MC,exacts⟩
  have e : Nat.nth Nat.Prime i=w 0 := by simpa [i] using exacts 0 hk
  rw [e]; dsimp [w]; omega

theorem arbitrarily_large (hp : PrimesOnForms) (hc : Covering) (m k L : ℕ)
    (hm : 0 < m) (hk : 1 < k) :
    ∃ i : ℕ, L < Nat.nth Nat.Prime i ∧ ∀ j : ℕ, j+1 < k →
      m ∣ Nat.nth Nat.Prime (i+j)+Nat.nth Nat.Prime (i+j+1) := by
  classical
  let M := m*(2*k.factorial)
  have hfac := Nat.factorial_pos k
  have hM : 1 < M := by dsimp [M]; nlinarith [Nat.mul_le_mul_right (2*k.factorial) (show 1 ≤ m by omega)]
  have mM : m ∣ M := dvd_mul_right _ _
  have kM : k.factorial ∣ M := dvd_mul_of_dvd_right (dvd_mul_left _ _) m
  obtain ⟨f,hf,units,adds⟩ := offsets M hM
  obtain ⟨i,b,large,divb,ids⟩ := place_offsets hp hc M k L (by omega) kM (by omega) f hf units
  refine ⟨i,large,?_⟩
  intro j hj
  rw [Nat.add_assoc i j 1,ids j (by omega),ids (j+1) hj]
  have common := mM.trans divb
  have sum := dvd_add (dvd_add common common) (mM.trans (adds j))
  simpa only [add_assoc,add_left_comm,add_comm] using sum

theorem conditional_lava (h1 : PrimesOnForms) (h2 : Covering) :
    type_of% @OMA.S_oeis_a401688.main := by
  intro m k hm hk
  obtain ⟨i,_,hi⟩ := arbitrarily_large h1 h2 m k 0 hm hk
  exact ⟨i,hi⟩

/-- At large primes one excludes at most one residue per selected form. -/
theorem local_forms {s : Finset ℕ} {A C : ℕ} (fac : s.card.factorial ∣ A)
    (cop : ∀ x ∈ s,(C+x).Coprime A) (q : ℕ) (hq : q.Prime) :
    ∃ r : ℕ, ∀ x ∈ s, ¬ q ∣ A*r+C+x := by
  classical
  by_cases qA : q ∣ A
  · refine ⟨0,?_⟩
    intro x hx
    simpa using (hq.coprime_iff_not_dvd.mp ((cop x hx).coprime_dvd_right qA).symm)
  · have sq : s.card < q := by
      by_contra! h
      exact qA ((hq.dvd_factorial.mpr h).trans fac)
    let : Fact q.Prime := ⟨hq⟩
    let bad : Finset (ZMod q) := s.image fun x : ℕ ↦ -((C : ZMod q)+(x : ZMod q))/(A : ZMod q)
    have hbad : bad.card < Fintype.card (ZMod q) := by
      rw [ZMod.card]; exact card_image_le.trans_lt sq
    obtain ⟨v,hv⟩ : ∃ v : ZMod q, v ∉ bad := by
      by_contra! h
      have all : bad=univ := eq_univ_of_forall h
      rw [all,card_univ] at hbad
      exact (lt_irrefl _ hbad)
    refine ⟨v.val,?_⟩
    intro x hx d
    have az : (A : ZMod q) ≠ 0 := fun e ↦ qA ((ZMod.natCast_eq_zero_iff _ _).mp e)
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at eq
    rw [ZMod.natCast_zmod_val] at eq
    apply hv
    apply mem_image.mpr
    refine ⟨x,hx,?_⟩
    apply (div_eq_iff az).mpr
    linear_combination -eq

/-- The common-slope forms satisfy Dickson’s polynomial and local hypotheses. -/
theorem dickson_forms (D : type_of% @Dickson.dickson_conjecture) : PrimesOnForms := by
  classical
  intro s A C hA hfac hc B
  let form := fun x : ℕ ↦ Polynomial.C (A : ℤ)*X+Polynomial.C ((C+x : ℕ) : ℤ)
  let forms := s.image form
  have nz : (A:ℤ)≠0 := by exact_mod_cast hA.ne'
  have ok : ∀ f ∈ forms, f.degree=1 ∧ BunyakovskyCondition f := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    have degree : (form x).degree=1 := Polynomial.degree_linear nz
    have rel : IsCoprime (A:ℤ) ((C+x : ℕ):ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using (hc x hx).symm)
    refine ⟨degree,degree.ge,irreducible_C_mul_X_add_C nz rel.isRelPrime,?_⟩
    dsimp [form]
    rw [leadingCoeff_linear nz]
    exact_mod_cast hA
  have local_ok : SchinzelCondition forms := by
    intro q hq
    obtain ⟨r,good⟩ := local_forms hfac hc q hq
    refine ⟨r,?_⟩
    intro f hf
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    have hn := good x hx
    simpa [form,add_assoc] using (show ¬(q : ℤ) ∣ ((A*r+C+x : ℕ) : ℤ) by exact_mod_cast hn)
  have inf := D forms ok local_ok
  have infset : {n : ℕ | ∀ f ∈ forms,(f.eval (n : ℤ)).natAbs.Prime}.Infinite :=
    Set.infinite_coe_iff.mp inf
  obtain ⟨n,hn,hB⟩ := infset.exists_gt B
  refine ⟨n,hB,?_⟩
  intro x hx
  have ep := hn (form x) (mem_image_of_mem _ hx)
  have eq : (form x).eval (n:ℤ) = ((A*n+C+x:ℕ):ℤ) := by
    simp [form,add_assoc]
  rw [eq,Int.natAbs_natCast] at ep
  exact ep

theorem lava_under_dickson (D : type_of% @Dickson.dickson_conjecture) :
    type_of% @OMA.S_oeis_a401688.main := conditional_lava (dickson_forms D) covering_holds

theorem unbounded_under_dickson (D : type_of% @Dickson.dickson_conjecture)
    (m k L : ℕ) (hm : 0 < m) (hk : 1 < k) :
    ∃ i : ℕ, L < Nat.nth Nat.Prime i ∧ ∀ j : ℕ, j+1 < k →
      m ∣ Nat.nth Nat.Prime (i+j)+Nat.nth Nat.Prime (i+j+1) :=
  arbitrarily_large (dickson_forms D) covering_holds m k L hm hk

/-- Any family of arbitrarily long runs yields infinitely many starting indices for each fixed length. -/
theorem infinite_from_all_lengths (lava : type_of% @OMA.S_oeis_a401688.main)
    (m k : ℕ) (hm : 0 < m) (hk : 1 < k) :
    {i : ℕ | ∀ j : ℕ,j+1 < k →
      m ∣ Nat.nth Nat.Prime (i+j)+Nat.nth Nat.Prime (i+j+1)}.Infinite := by
  intro fin
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨i,block⟩ := lava m (k+B+1) hm (by omega)
  have mem : i+(B+1) ∈ {i : ℕ | ∀ j : ℕ,j+1 < k →
      m ∣ Nat.nth Nat.Prime (i+j)+Nat.nth Nat.Prime (i+j+1)} := by
    intro j hj
    simpa only [Nat.add_assoc] using block (B+1+j) (by omega)
  have := hB mem
  omega

/-- Choose increasing prime offsets in the prescribed classes by Dirichlet’s theorem. -/
theorem residues_on_offsets {m k : ℕ} (hm : 0 < m) (a : ℕ → ℕ)
    (ha : ∀ j, (a j).Coprime m) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ j,(f j).Coprime (m*k.factorial)) ∧
      ∀ j, f j ≡ a j [MOD m] := by
  classical
  choose p big primes residues using fun j B ↦ Nat.forall_exists_prime_gt_and_modEq B hm.ne' (ha j)
  let f : ℕ → ℕ := Nat.rec (p 0 k) fun j prev ↦ p (j+1) (max prev k)
  have fromp (j) : ∃ B : ℕ, k ≤ B ∧ f j=p j B := by
    cases j with
    | zero => exact ⟨k,le_rfl,rfl⟩
    | succ j => exact ⟨max (f j) k,le_max_right _ _,rfl⟩
  refine ⟨f,strictMono_nat_of_lt_succ ?_,?_,?_⟩
  · intro j
    exact (le_max_left (f j) k).trans_lt (big (j+1) _)
  · intro j
    obtain ⟨B,hB,e⟩ := fromp j
    rw [e]
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(residues j B).gcd_eq.trans (ha j),
        (primes j B).coprime_factorial_of_lt (hB.trans_lt (big j B))⟩
  · intro j
    obtain ⟨B,_,e⟩ := fromp j
    rw [e]; exact residues j B

theorem each_residue_word (H : PrimesOnForms) (m k L : ℕ) (hm : 0 < m) (hk : 0 < k)
    (a : ℕ → ℕ) (ha : ∀ j < k,(a j).Coprime m) :
    ∃ i : ℕ,L < Nat.nth Nat.Prime i ∧
      ∀ j < k, Nat.nth Nat.Prime (i+j) ≡ a j [MOD m] := by
  let seq := fun j ↦ if j<k then a j else 1
  have hs j : (seq j).Coprime m := by
    dsimp [seq]; split
    next h => exact ha j h
    next => simp
  obtain ⟨f,hf,cop,classes⟩ := residues_on_offsets (k:=k) hm seq hs
  obtain ⟨i,b,hi,mul,block⟩ := place_offsets H covering_holds (m*k.factorial) k L
    (Nat.mul_pos hm (Nat.factorial_pos _)) (dvd_mul_left _ _) hk f hf cop
  have div : m ∣ b := (dvd_mul_right m k.factorial).trans mul
  refine ⟨i,hi,?_⟩
  intro j hj
  rw [block j hj]
  have e : b+f j ≡ f j [MOD m] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr div).add_right (f j)
  simpa [seq,hj] using e.trans (classes j)

/-- Every finite word of reduced classes appears infinitely often under Dickson’s conjecture. -/
theorem infinitely_many_residue_words (D : type_of% @Dickson.dickson_conjecture)
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (a : ℕ → ℕ)
    (ha : ∀ j < k,(a j).Coprime m) :
    {i : ℕ | ∀ j < k,Nat.nth Nat.Prime (i+j) ≡ a j [MOD m]}.Infinite := by
  intro fin
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨i,hi,mem⟩ := each_residue_word (dickson_forms D) m k
    (Nat.nth Nat.Prime B) hm hk a ha
  have above : B < i := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp hi
  exact above.not_ge (hB mem)

end PrimePatterns
