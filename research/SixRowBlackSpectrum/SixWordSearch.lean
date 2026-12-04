import SixBandWords

/-! Enumeration by reading the first band and recursively removing its forced reflection. -/
namespace SixWordSearch
open SixStripData SixStripReversal SixBandWords SixTransferSeeds

def branch {α β : Type} (choices : List ℕ) (test : ℕ → Bool) (next : ℕ → List α) (put : ℕ → α → β) :=
  choices.flatMap fun x => if test x then (next x).map (put x) else []

theorem branch_mem {α β : Type} {choices : List ℕ} {test : ℕ → Bool}
    {next : ℕ → List α} {put : ℕ → α → β} {v : β} :
    v ∈ branch choices test next put ↔ ∃ x ∈ choices, test x=true ∧ ∃ u ∈ next x, put x u=v := by
  unfold branch
  rw [List.mem_flatMap]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  by_cases hx : test x=true <;> simp [hx]

theorem branch_nodup {α β : Type} {choices : List ℕ} {test : ℕ → Bool}
    {next : ℕ → List α} {put : ℕ → α → β} (key : β → ℕ) (hs : choices.Nodup)
    (clear : ∀ x u, key (put x u)=x) (inj : ∀ x, Function.Injective (put x))
    (h : ∀ x ∈ choices, (next x).Nodup) : (branch choices test next put).Nodup := by
  apply List.nodup_flatMap.2
  constructor
  · intro x hx
    split
    · exact (h _ hx).map (inj x)
    · exact List.nodup_nil
  · apply hs.imp
    intro x y hxy z hx hy
    change z ∈ (if test x then (next x).map (put x) else []) at hx
    change z ∈ (if test y then (next y).map (put y) else []) at hy
    split at hx <;> try simp only [List.not_mem_nil] at hx
    split at hy <;> try simp only [List.not_mem_nil] at hy
    obtain ⟨u,_,eu⟩ := List.mem_map.1 hx
    obtain ⟨v,_,ev⟩ := List.mem_map.1 hy
    exact hxy ((clear x u).symm.trans ((congrArg key (eu.trans ev.symm)).trans (clear y v)))

def tails (odd : Bool) : ℕ → ℕ → List (List ℕ)
  | 0, x => if odd then (centers.filter (ordered x)).map (fun y => [y])
      else if ordered x (reflect x) then [[]] else []
  | n+1, x => branch bands (ordered x) (tails odd n) wrap

def retained (odd : Bool) (n : ℕ) := 2*n+(if odd then 1 else 0)

theorem tails_spec (odd : Bool) (n x : ℕ) (v : List ℕ) :
    v ∈ tails odd n x ↔ v.length=retained odd n ∧ middle x v := by
  induction n generalizing x v with
  | zero =>
    cases odd with
    | false =>
      simp only [tails,Bool.false_eq_true,ite_false,retained,Nat.mul_zero,Nat.add_zero]
      constructor
      · intro h
        split at h <;> try simp only [List.not_mem_nil] at h
        obtain rfl := List.mem_singleton.1 h
        exact ⟨rfl,(middle_nil x).2 (by assumption)⟩
      · rintro ⟨h,m⟩
        obtain rfl := List.length_eq_zero_iff.1 h
        simp [(middle_nil x).1 m]
    | true =>
      simp only [tails,ite_true,retained,Nat.mul_zero,Nat.zero_add,List.mem_map,List.mem_filter]
      constructor
      · rintro ⟨y,⟨hy,ok⟩,rfl⟩
        exact ⟨rfl,(middle_one ..).2 ⟨hy,ok⟩⟩
      · rintro ⟨h,m⟩
        obtain ⟨y,rfl⟩ := List.length_eq_one_iff.1 h
        exact ⟨y,(middle_one ..).1 m,rfl⟩
  | succ n ih =>
    rw [tails,branch_mem]
    constructor
    · rintro ⟨y,hy,edge,u,hu,rfl⟩
      obtain ⟨len,hm⟩ := (ih y u).1 hu
      refine ⟨?_,(middle_wrap ..).2 ⟨hy,edge,hm⟩⟩
      simp only [wrap,List.length_cons,List.length_append,List.length_nil]
      unfold retained at *
      omega
    · rintro ⟨len,hm⟩
      obtain ⟨y,u,z,rfl⟩ := split_word (v:=v) (by unfold retained at len; omega)
      obtain rfl := (ends_match hm.2.1).symm
      obtain ⟨hy,edge,inside⟩ := (middle_wrap x y u).1 hm
      refine ⟨y,hy,edge,u,(ih y u).2 ⟨?_,inside⟩,rfl⟩
      simp only [List.length_cons,List.length_append,List.length_nil] at len
      unfold retained at *
      omega

theorem tails_nodup (odd : Bool) (n x : ℕ) : (tails odd n x).Nodup := by
  induction n generalizing x with
  | zero =>
    cases odd
    · simp only [tails,Bool.false_eq_true,ite_false]
      split <;> simp
    · exact (centers_nodup.filter _).map (fun a b h => (List.cons.inj h).1)
  | succ n ih =>
    exact branch_nodup (fun v => v.headD 0) bands_nodup (fun _ _ => rfl) wrap_injective (fun t _ => ih t)

def words : ℕ → ℕ → List (List ℕ)
  | 0, f => if zeroOK f then [[]] else []
  | 1, f => (centers.filter (starts f)).map (fun y => [y])
  | m+2, f => branch bands (starts f) (tails (m%2=1) (m/2)) wrap

def codes (s : ℕ) := frames.flatMap fun f => (words s f).map (fun v => (f,v))

theorem words_nodup (s f : ℕ) : (words s f).Nodup := by
  match s with
  | 0 =>
    change (if zeroOK f then ([[]] : List (List ℕ)) else []).Nodup
    split <;> decide
  | 1 => exact (centers_nodup.filter _).map (fun a b h => (List.cons.inj h).1)
  | _+2 =>
    exact branch_nodup (fun v => v.headD 0) bands_nodup (fun _ _ => rfl) wrap_injective
      (fun t _ => tails_nodup _ _ t)

theorem codes_nodup (s : ℕ) : (codes s).Nodup := by
  exact branch_nodup Prod.fst frames_nodup (fun _ _ => rfl) (fun _ _ _ h => congrArg Prod.snd h)
    (fun x _ => words_nodup s x) (test:=fun _ => true)

theorem codes_mem {s f : ℕ} {v : List ℕ} : (f,v) ∈ codes s ↔ f ∈ frames ∧ v ∈ words s f := by
  simp [codes]

end SixWordSearch
