import KaprekarCutPairs

/-! Complete enumeration of the complementary cut pairs of a repeated histogram. -/
namespace RepeatedCutPairs
open KaprekarCutPairs

def boundaries (B t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (t/2)).image (fun r => (r*B,(t-r)*B))

def opposite (B t p : ℕ) (d : ℕ × ℕ) := (p*B+d.1,(t-1-p)*B+d.2)

def middle (B t : ℕ) (d : ℕ × ℕ) := (t/2*B+d.1,t/2*B+d.2)

def across (B M t : ℕ) (f : ℕ → ℕ) :=
  ((Finset.range (t/2)) ×ˢ orderedPairs B M f).image (fun z => opposite B t z.1 z.2)

def central (B M t : ℕ) (f : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  if t%2=1 then (pairs B M f).image (middle B t) else ∅

theorem packed_mem {B M t p q a b : ℕ} {f : ℕ → ℕ} (bd : PrefixBounds B M f)
    (ha : a<B) (hb : b<B) (hp : p<t) (hq : q<t) :
    (p*B+a,q*B+b)∈pairs (t*B) (t*M) (repeated B M f) ↔
    (a=0 ∧ b=0 ∧ 0<p ∧ p ≤ t/2 ∧ q=t-p) ∨
    (p<t/2 ∧ q=t-1-p ∧ (a,b)∈orderedPairs B M f) ∨
    (t%2=1 ∧ p=t/2 ∧ q=t/2 ∧ (a,b)∈pairs B M f) := by
  rw [mem_pairs,packed_le ha hb,equality_iff bd ha hb]
  have fitq := fit hb hq
  constructor
  · rintro ⟨sep,_,full|part⟩
    · obtain ⟨rfl,rfl,sum⟩ := full
      exact Or.inl ⟨rfl,rfl,by omega,by omega,by omega⟩
    · obtain ⟨hit,sum⟩ := part
      by_cases less : p<q
      · exact Or.inr (Or.inl ⟨by omega,by omega,hit⟩)
      · refine Or.inr (Or.inr ⟨by omega,by omega,by omega,?_⟩)
        exact Finset.mem_filter.mpr ⟨hit,by omega⟩
  · rintro (⟨rfl,rfl,pos,half,rfl⟩|⟨lt,rfl,hit⟩|⟨odd,rfl,rfl,hit⟩)
    · exact ⟨by omega,fitq,Or.inl ⟨rfl,rfl,by omega⟩⟩
    · exact ⟨Or.inl (by omega),fitq,Or.inr ⟨hit,by omega⟩⟩
    · obtain ⟨ord,le⟩ := Finset.mem_filter.mp hit
      exact ⟨Or.inr ⟨rfl,le⟩,fitq,Or.inr ⟨ord,by omega⟩⟩

theorem all_pairs {B M : ℕ} {f : ℕ → ℕ} (hb : 0<B) (bd : PrefixBounds B M f) (t : ℕ) :
    pairs (t*B) (t*M) (repeated B M f)=
      boundaries B t ∪ across B M t f ∪ central B M t f := by
  ext z
  obtain ⟨i,j⟩ := z
  constructor
  · intro hit
    obtain ⟨le,jt,_⟩ := mem_pairs.mp hit
    let p := i/B
    let q := j/B
    let a := i%B
    let b := j%B
    have ha : a<B := Nat.mod_lt _ hb
    have zb : b<B := Nat.mod_lt _ hb
    have hp : p<t := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
    have hq : q<t := (Nat.div_lt_iff_lt_mul hb).mpr jt
    have fi : p*B+a=i := expand i B
    have fj : q*B+b=j := expand j B
    rw [←fi,←fj] at hit ⊢
    obtain full|edge|mid := (packed_mem bd ha zb hp hq).mp hit
    · obtain ⟨az,bz,pos,half,other⟩ := full
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨p,Finset.mem_Icc.mpr ⟨pos,half⟩,by rw [az,bz,other]; simp⟩
    · obtain ⟨left,other,ord⟩ := edge
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(p,(a,b)),Finset.mem_product.mpr ⟨Finset.mem_range.mpr left,ord⟩,
        by simp only [opposite,other]⟩
    · obtain ⟨odd,mp,mq,both⟩ := mid
      apply Finset.mem_union_right
      rw [central,if_pos odd]
      exact Finset.mem_image.mpr ⟨(a,b),both,by simp only [middle,mp,mq]⟩
  · intro hit
    obtain h|h := Finset.mem_union.mp hit
    · obtain h|h := Finset.mem_union.mp h
      · obtain ⟨p,mem,e⟩ := Finset.mem_image.mp h
        obtain ⟨pos,half⟩ := Finset.mem_Icc.mp mem
        have good := (packed_mem (M:=M) (p:=p) (q:=t-p) (t:=t) bd hb hb (by omega) (by omega)).mpr
          (Or.inl ⟨rfl,rfl,pos,half,rfl⟩)
        rw [←e]
        simpa only [Nat.add_zero] using good
      · obtain ⟨⟨p,a,b⟩,mem,e⟩ := Finset.mem_image.mp h
        obtain ⟨left,ord⟩ := Finset.mem_product.mp mem
        have lt := Finset.mem_range.mp left
        obtain ⟨ha,zb,_⟩ := mem_ordered.mp ord
        rw [←e]
        exact (packed_mem (t:=t) bd ha zb (by omega) (by omega)).mpr (Or.inr (Or.inl ⟨lt,rfl,ord⟩))
    · by_cases odd : t%2=1
      · rw [central,if_pos odd] at h
        obtain ⟨⟨a,b⟩,mem,e⟩ := Finset.mem_image.mp h
        obtain ⟨le,zb,_⟩ := mem_pairs.mp mem
        have ha : a<B := by omega
        rw [←e]
        exact (packed_mem (t:=t) bd ha zb (by omega) (by omega)).mpr (Or.inr (Or.inr ⟨odd,rfl,rfl,mem⟩))
      · simp [central,odd] at h

end RepeatedCutPairs
