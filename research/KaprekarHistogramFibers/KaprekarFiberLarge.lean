import KaprekarFiberTotals

/-! Beyond the small-width exceptions, three or more available bins beat the extra short lift. -/
namespace KaprekarFiberLarge
open BalancedDigitProducts KaprekarFiberUpper KaprekarFiberSharp KaprekarFiberIntegers
open KaprekarImageWords Finset

private theorem best_two (n : ℕ) : best 2 n=(n/2+1)*(n-n/2+1) := by
  have decomp := Nat.div_add_mod n 2
  have modlt := Nat.mod_lt n (by decide : 0<2)
  by_cases even : n%2=0
  · have eq : n-n/2=n/2 := by omega
    simp [best,even,eq,pow_two]
  · have odd : n%2=1 := by omega
    have eq : n-n/2=n/2+1 := by omega
    simp [best,odd,eq]

theorem three_bins {k n : ℕ} (hk : 3≤k) (hn : 3≤n) : best 2 n+1≤best k n := by
  let a := n-n/2
  let c := n/2
  have a2 : 2≤a := by unfold a; omega
  have ci : 1≤c := by unfold c; omega
  let g (i : ℕ) := if i=0 then a-1 else if i=1 then c else if i=2 then 1 else 0
  have sub : range 3 ⊆ range k := Finset.range_mono hk
  have zero {i : ℕ} (hi : i∉range 3) : g i=0 := by
    have h : ¬i<3 := fun lt => hi (mem_range.mpr lt)
    simp only [g,if_neg (by omega : i≠0),if_neg (by omega : i≠1),if_neg (by omega : i≠2)]
  have cap : ∑ i∈range k,g i≤n := by
    rw [← Finset.sum_subset sub (fun i _ hi => zero hi)]
    norm_num [Finset.sum_range_succ,g]
    unfold a c at *; omega
  have bnd := BalancedDigitProducts.bound (range k) g n (by simp; omega) cap
  rw [Finset.card_range,← Finset.prod_subset sub (fun i _ hi => by rw [zero hi,zero_add])] at bnd
  norm_num [Finset.prod_range_succ,g,show a-1+1=a by omega] at bnd
  rw [best_two]
  change (c+1)*(a+1)+1≤best k n
  have diff : 0≤(a-2)*(c+1) := Nat.zero_le _
  nlinarith [Nat.sub_add_cancel a2]

theorem large_width {b w : ℕ} (base : 8≤b) (width : 10≤w) :
    peak b w=best (KaprekarFiberFactors.interior b) (w/2-2) := by
  let h := KaprekarFiberFactors.interior b
  let n := w/2-2
  have h3 : 3≤h := by unfold h KaprekarFiberFactors.interior KaprekarImageCodes.half; omega
  have n3 : 3≤n := by unfold n; omega
  have gt := three_bins h3 n3
  have b3 : 3≤best 2 n+1 := by
    rw [best_two]
    have p : 1≤n/2 := by omega
    nlinarith [Nat.sub_add_cancel (show n/2≤n by omega)]
  rw [peak,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  change max 3 (max (best h n) (best (min 2 h) n+1))=best h n
  rw [min_eq_left (by omega),max_eq_left gt,max_eq_right (b3.trans gt)]

theorem decimal_eight :
    IsGreatest ((fun h => (integerFiber 10 8 h).ncard) '' integerImage 10 8) 5 := by
  have eq : peak 10 8=5 := by decide
  exact eq ▸ largest_integers (w:=8) (by decide : 2≤10)

end KaprekarFiberLarge
