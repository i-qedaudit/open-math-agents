import KaprekarFixedBalance

/-! Realization and uniqueness of zero-free fixed digit multisets in arbitrary bases. -/
namespace KaprekarBandRealization
open KaprekarDigits KaprekarWidth KaprekarNatural LiftCore NinePairs NestedKaprekarBands KaprekarFixedBalance

/-- The positional number obtained by one sorted subtraction on a word. -/
def number (base : ℕ) (s : List ℤ) : ℕ :=
  Nat.ofDigits base ((fixed (base:ℤ) s).map Int.toNat)

def indicator (j d : ℤ) : ℤ := if d=j then 1 else 0

theorem indicator_sum (j : ℤ) (w : List ℤ) :
    (w.map (indicator j)).sum=(w.count j:ℤ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases eq : a=j
    · subst a; simp [indicator,ih,add_comm]
    · simp [indicator,ih,eq]

theorem fixed_perm {u v : Word} (B : ℤ) (p : u.Perm v) : fixed B u=fixed B v := by
  have eq : sorted u=sorted v :=
    ((List.perm_insertionSort _ u).trans (p.trans (List.perm_insertionSort _ v).symm)).eq_of_pairwise'
      (List.pairwise_insertionSort ..) (List.pairwise_insertionSort ..)
  simp only [fixed,eq,p.length_eq]

private theorem trim_positive {w : Word} (pos : ∀ d ∈ w, 0 < d) : trim w=w := by
  have eq : w.reverse.dropWhile (· == (0:ℤ))=w.reverse := by
    cases h : w.reverse with
    | nil => rfl
    | cons a l =>
      have mem : a ∈ w := List.mem_reverse.mp (h ▸ List.mem_cons_self ..)
      simp [(pos a mem).ne']
  simp only [trim,eq,List.reverse_reverse]

theorem digits_injective {b n q : ℕ} (eq : digits b n=digits b q) : n=q := by
  have h := congrArg (fun v : List ℤ => Nat.ofDigits b (v.map Int.toNat)) eq
  simpa [digits,List.map_map,Function.comp_def,Nat.ofDigits_digits] using h

theorem realization {b : ℕ} (hb : 2 ≤ b) {s : Word} (pos : ∀ d ∈ s, 0 < d)
    (perm : (fixed (b:ℤ) s).Perm s) :
    digits b (number b s)=fixed (b:ℤ) s ∧ step b (number b s)=number b s ∧
      ∀ n, (digits b n).Perm s → step b n=n → n=number b s := by
  let w := fixed (b:ℤ) s
  have validW : valid (b:ℤ) w := fixed_valid (by omega) s
  have positive (d : ℤ) (h : d ∈ w) := pos d (perm.mem_iff.mp h)
  have bounds : ∀ d ∈ w.map Int.toNat, d<b := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have := validW a ha
    omega
  have last : ∀ he : w.map Int.toNat≠[], (w.map Int.toNat).getLast he≠0 := by
    intro he
    have member := List.getLast_mem he
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp member
    have := positive a ha
    omega
  have word : digits b (number b s)=w := by
    change ((Nat.digits b (Nat.ofDigits b (w.map Int.toNat))).map fun d : ℕ => (d:ℤ))=w
    rw [Nat.digits_ofDigits _ (by omega) _ bounds last,List.map_map]
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left (fun d hd => Int.toNat_of_nonneg (validW d hd).1)
  have send {n : ℕ} (p : (digits b n).Perm s) : step b n=number b s := by
    apply digits_injective (b:=b)
    rw [natural_step hb,word]
    change trim (fixed (b:ℤ) (digits b n))=w
    rw [fixed_perm _ p]
    exact trim_positive positive
  exact ⟨word,send (word ▸ perm),fun n p fx => fx ▸ send (n:=n) p⟩

/- The sorted paired-run construction is also used by NinePairs.transition. -/
private theorem wrap_many {lo hi : ℤ} (lt : lo < hi) (k : ℕ) {w p : Word} {z : ℕ} (peel : Peel w p z) :
    Peel (List.replicate k lo ++ w ++ List.replicate k hi)
      (List.replicate k (hi-lo)++p) z := by
  induction k with
  | zero => simpa using peel
  | succ k ih =>
    have h := Peel.wrap lo hi lt ih
    simpa only [List.replicate_succ (a:=lo),List.replicate_succ' (a:=hi),List.replicate_succ (a:=hi-lo),
      List.cons_append,List.append_assoc] using h

theorem ordered_source (m : ℤ) (z : ℕ) (rs : List Band) {lo hi : ℤ} (ok : nested m lo hi rs) :
    (∀ d∈source m z rs, lo≤d ∧ d≤hi) ∧ (source m z rs).Pairwise (· ≤ ·) ∧
      Peel (source m z rs) (gaps rs) z := by
  induction rs generalizing lo hi with
  | nil =>
    exact ⟨fun d hd => (List.eq_of_mem_replicate hd) ▸ ok,List.pairwise_replicate_of_refl,Peel.flat m z⟩
  | cons r rs ih =>
    obtain ⟨l,lt,h,inner⟩ := ok
    obtain ⟨bd,ord,peel⟩ := ih inner
    have left : (List.replicate r.copies r.low ++ source m z rs).Pairwise (· ≤ ·) :=
      List.pairwise_append.mpr ⟨List.pairwise_replicate_of_refl,ord,
        fun a ha b hb => (List.eq_of_mem_replicate ha) ▸ (bd b hb).1⟩
    have upper {d : ℤ} (hd : d∈List.replicate r.copies r.low ++ source m z rs) : d≤r.high := by
      rcases List.mem_append.mp hd with hd|hd
      · exact (List.eq_of_mem_replicate hd) ▸ le_of_lt lt
      · exact (bd d hd).2
    refine ⟨?_,List.pairwise_append.mpr ⟨left,List.pairwise_replicate_of_refl,
      fun a ha b hb => (List.eq_of_mem_replicate hb) ▸ upper ha⟩,wrap_many lt r.copies peel⟩
    intro d hd
    simp only [source,List.mem_append] at hd
    rcases hd with (ha|mid)|hb
    · have eq := List.eq_of_mem_replicate ha; omega
    · have bounds := bd d mid; omega
    · have eq := List.eq_of_mem_replicate hb; omega

/-- The linear equations suffice for fixedness whenever every source digit is positive.
    Neither the input width nor the positive run multiplicities are bounded. -/
theorem balanced {b : ℕ} (hb : 2 ≤ b) (rs : List Band) (m : ℤ) (z : ℕ)
    (nested' : nested m 1 ((b:ℤ)-1) rs) {a d : ℤ}
    (outer : (gaps rs).head?=some a) (inner : (gaps rs).getLast?=some d)
    (balance : ∀ f : ℤ → ℤ, totalLoss ((b:ℤ)-1) f rs+(z:ℤ)*(f m-f ((b:ℤ)-1)) =
      f (d-1)-f d+f ((b:ℤ)-a)-f ((b:ℤ)-1-a)) :
    (digits b (number b (source m z rs))).Perm (source m z rs) ∧
    step b (number b (source m z rs))=number b (source m z rs) ∧
    ∀ n, (digits b n).Perm (source m z rs) → step b n=n → n=number b (source m z rs) := by
  obtain ⟨bd,ord,hp⟩ := ordered_source m z rs nested'
  obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp outer
  rw [List.getLast?_eq_head?_reverse] at inner
  obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp inner
  have rev : (a::t).reverse=d::u := ht ▸ hu
  have v : valid (b:ℤ) (source m z rs) := by
    intro e he
    have := bd e he
    omega
  have stepEq := fixed_of_peel (by omega : (2:ℤ) ≤ b) v (List.Perm.refl _) ord (ht ▸ hp) rev
  have per : (fixed (b:ℤ) (source m z rs)).Perm (source m z rs) := by
    apply List.perm_iff_count.mpr
    intro j
    let f := indicator j
    have acc := accounting ((b:ℤ)-1) f m z rs
    have bal := balance f
    have out := output_stat (b:ℤ) a d t u z rev f
    rw [ht] at acc
    rw [stepEq]
    have eq : ((output (b:ℤ) a d t u z).map f).sum=((source m z rs).map f).sum := by
      linarith only [acc,bal,out]
    simpa only [f,indicator_sum,Nat.cast_inj] using eq
  obtain ⟨word,point,unq⟩ := realization hb (fun v hv => (bd v hv).1) per
  exact ⟨word ▸ per,point,unq⟩

end KaprekarBandRealization
