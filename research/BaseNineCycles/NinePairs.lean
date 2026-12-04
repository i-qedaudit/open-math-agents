import LiftRegular

/-! Run-length witnesses for the signed differences of a sorted base-nine digit core. -/
namespace NinePairs
open KaprekarDigits LiftCore LiftBags

structure Band where
  low : ℤ
  high : ℤ
  copies : ℕ

/-- Starting at the two ends, the same number of low and high digits is used in each band. -/
def source (m : ℤ) (z : ℕ) : List Band → Word
  | [] => List.replicate z m
  | r::rs => List.replicate r.copies r.low ++ source m z rs ++ List.replicate r.copies r.high

def gaps : List Band → Word
  | [] => []
  | r::rs => List.replicate r.copies (r.high-r.low) ++ gaps rs

def nested (m : ℤ) : ℤ → ℤ → List Band → Prop
  | lo, hi, [] => lo ≤ m ∧ m ≤ hi
  | lo, hi, r::rs => lo ≤ r.low ∧ r.low < r.high ∧ r.high ≤ hi ∧ nested m r.low r.high rs

def counts (f : Band → Bag) : List Band → Bag
  | [] => 0
  | r::rs => r.copies • f r + counts f rs

def inPair (r : Band) : Bag := {r.low}+{r.high}
def outPair (r : Band) : Bag := {r.high-r.low}+{8-(r.high-r.low)}
def input (rs : List Band) (m : ℤ) (z : ℕ) := counts inPair rs + z • {m}
def result (rs : List Band) (z : ℕ) := counts outPair rs + z • {(8:ℤ)}

private theorem wrap_many {lo hi : ℤ} (lt : lo < hi) (k : ℕ) {w p : Word} {z : ℕ} (peel : Peel w p z) :
    Peel (List.replicate k lo ++ w ++ List.replicate k hi)
      (List.replicate k (hi-lo)++p) z := by
  induction k with
  | zero => simpa using peel
  | succ k ih =>
    have h := Peel.wrap lo hi lt ih
    simpa only [List.replicate_succ (a:=lo),List.replicate_succ' (a:=hi),List.replicate_succ (a:=hi-lo),
      List.cons_append,List.append_assoc] using h

private theorem ordered_source (m : ℤ) (z : ℕ) (rs : List Band) {lo hi : ℤ} (ok : nested m lo hi rs) :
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

private theorem source_counts (rs : List Band) (m : ℤ) (z : ℕ) : bag (source m z rs)=input rs m z := by
  induction rs with
  | nil => simp [source,input,counts,bag_replicate]
  | cons r rs ih =>
    simp only [source,bag_append,bag_replicate,ih,input,counts,inPair,smul_add]
    ac_rfl

private theorem gap_counts (rs : List Band) :
    bag (gaps rs)+(bag (gaps rs)).map (fun d => 8-d)=counts outPair rs := by
  induction rs with
  | nil => simp [gaps,counts,bag]
  | cons r rs ih =>
    simp only [gaps,bag_append,bag_replicate,Multiset.map_add,Multiset.map_nsmul,Multiset.map_singleton,
      counts,outPair,smul_add,← ih]
    ac_rfl

/-- Checking the two multisets and a unit gap proves a step of ordinary digit subtraction. -/
theorem transition {x y : Bag} (rs : List Band) (m : ℤ) (z : ℕ) (ok : nested m 1 8 rs)
    (one : (1:ℤ) ∈ gaps rs) (src : input rs m z=x) (dst : result rs z=y) :
    ready 8 x ∧ advance 8 x=y := by
  obtain ⟨bd,ord,peel⟩ := ordered_source m z rs ok
  have sorted := ordered_repr ord ((source_counts rs m z).trans src)
  rw [ready,advance,sorted]
  refine ⟨⟨bd,?_⟩,?_⟩
  · rw [diffs_peel peel]
    exact List.mem_append_left _ (List.mem_append_left _ one)
  · rw [reduced_peel (by decide) peel bd,bag_append,bag_append,bag_replicate,bag_map,
      show bag (gaps rs).reverse=bag (gaps rs) from Multiset.coe_reverse _]
    rw [← dst,result,← gap_counts]
    ac_rfl

end NinePairs
