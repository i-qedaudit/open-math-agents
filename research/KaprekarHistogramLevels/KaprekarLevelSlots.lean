import KaprekarMultiplicityRecurrence

/-! Recurrences for assigning multiplicity to a free or a product-constrained label. -/
namespace KaprekarLevelSlots
open Finset Finset.HasAntidiagonal KaprekarMultiplicityKernels KaprekarMultiplicityRecurrence

private def term (e f n : ℕ) := if e≤n then (n-e+f).choose f else 0

private theorem free_term (e f n : ℕ) : term e (f+1) n=∑ z∈antidiagonal n, term e f z.2 := by
  induction n with
  | zero =>
    cases e with
    | zero => simp [term]
    | succ e => simp [term]
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ,← ih]
    change term e (f+1) (n+1)=term e f (n+1)+term e (f+1) n
    by_cases le : e≤n
    · simp only [term,if_pos le,if_pos (show e≤n+1 by omega)]
      have eq : n+1-e+(f+1)=n+1-e+f+1 := by omega
      rw [eq,Nat.choose_succ_succ,show n+1-e+f=n-e+(f+1) by omega]
    · by_cases hit : e=n+1
      · subst e; simp [term]
      · simp [term,le,show ¬e≤n+1 by omega]

theorem free_slot (a f n v : ℕ) :
    count a (f+1) n v=∑ z∈antidiagonal n, count a f z.2 v := by
  change (∑ xs∈tuples a v, term (excess xs) (f+1) n)=
    ∑ z∈antidiagonal n, ∑ xs∈tuples a v, term (excess xs) f z.2
  rw [Finset.sum_comm (s:=antidiagonal n) (t:=tuples a v)]
  exact sum_congr rfl (fun xs _ => free_term ..)

theorem product_slot (a f n v : ℕ) :
    count (a+1) f n v = ∑ z∈antidiagonal n,
      if z.1+1∣v ∧ v≠0 then count a f z.2 (v/(z.1+1)) else 0 := by
  rw [split_factor,← Finset.sum_filter,← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun z _ => z.1+1)
  · intro z hz
    obtain ⟨mem,dv,ne⟩ := mem_filter.mp hz
    have sum := mem_antidiagonal.mp mem
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,ne⟩,by omega⟩
  · intro x hx y hy eq
    have ex := mem_antidiagonal.mp (mem_filter.mp hx).1
    have ey := mem_antidiagonal.mp (mem_filter.mp hy).1
    exact Prod.ext (by omega) (by omega)
  · intro d hd
    obtain ⟨dv,fit⟩ := mem_filter.mp hd
    obtain ⟨div,ne⟩ := Nat.mem_divisors.mp dv
    have pos : 0<d := by by_contra! h; simp_all
    have eq : d-1+1=d := by omega
    refine ⟨(d-1,n-(d-1)),mem_filter.mpr ⟨mem_antidiagonal.mpr ?_,?_⟩,eq⟩
    · change d-1+(n-(d-1))=n; omega
    · simpa only [eq] using And.intro div ne
  · intro z hz
    have val := mem_antidiagonal.mp (mem_filter.mp hz).1
    congr 1; omega

end KaprekarLevelSlots
