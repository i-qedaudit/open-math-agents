import KaprekarDigits

/-! A finite complement for two coprime linear representation problems. -/
namespace ElevenWidthArithmetic

def possible (w : ℕ) := ∃ k t : ℕ, 0 < k ∧ Nat.Coprime k t ∧
    (w=2+15*k+4*t ∨ w=2+15*k+9*t)

private theorem long {L k : ℕ} (choices : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=6 ∨ k=8)
    (eq : L=15*k+4*((L-15*k)/4))
    (two : 2 ∣ k → ¬ 2 ∣ (L-15*k)/4) (three : 3 ∣ k → ¬ 3 ∣ (L-15*k)/4) :
    possible (L+2) := by
  let t := (L-15*k)/4
  have p : 2 ∣ k → Nat.Coprime 2 t := fun h => Nat.prime_two.coprime_iff_not_dvd.mpr (two h)
  have q : 3 ∣ k → Nat.Coprime 3 t := fun h => Nat.prime_three.coprime_iff_not_dvd.mpr (three h)
  refine ⟨k,t,by omega,?_,Or.inl (by dsimp [t]; omega)⟩
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Nat.coprime_one_left _
  · exact p (by decide)
  · exact q (by decide)
  · exact (p (by decide)).pow_left 2
  · exact (p (by decide)).mul_left (q (by decide))
  · exact (p (by decide)).pow_left 3

private theorem outside_three {L : ℕ} (large : 270 ≤ L) (nd : L%3≠0) : possible (L+2) := by
  have lim : L%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases r : L%8
  · apply long (k:=4) (by decide) <;> omega
  · apply long (k:=3) (by decide) <;> omega
  · apply long (k:=2) (by decide) <;> omega
  · apply long (k:=1) (by decide) <;> omega
  · apply long (k:=8) (by decide) <;> omega
  · apply long (k:=3) (by decide) <;> omega
  · apply long (k:=6) (by decide) <;> omega
  · apply long (k:=1) (by decide) <;> omega

private theorem short_three {m t : ℕ} (choices : t=1 ∨ t=3 ∨ t=9 ∨ t=27) (nd : m%3≠0)
    (pos : 0 < (m-3*t)/5) (eq : m=5*((m-3*t)/5)+3*t) : possible (3*m+2) := by
  let k := (m-3*t)/5
  have cop : Nat.Coprime 3 k := Nat.prime_three.coprime_iff_not_dvd.mpr (by dsimp [k]; omega)
  refine ⟨k,t,pos,?_,Or.inr (by dsimp [k]; omega)⟩
  rcases choices with rfl|rfl|rfl|rfl
  · exact Nat.coprime_one_right _
  · exact cop.symm
  · exact (cop.pow_left 2).symm
  · exact (cop.pow_left 3).symm

private theorem inside_three {m : ℕ} (large : 90 ≤ m) : possible (3*m+2) := by
  by_cases three : 3 ∣ m
  · obtain ⟨v,rfl⟩ := three
    by_cases rem : v%3=0
    · have cop := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ v-5 by omega)
      exact ⟨3,v-5,by decide,cop,Or.inr (by omega)⟩
    · have cop := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬ 3 ∣ v-15 by omega)
      exact ⟨9,v-15,by decide,cop.pow_left 2,Or.inr (by omega)⟩
  by_cases five : 5 ∣ m
  · obtain ⟨v,rfl⟩ := five
    have prime : Nat.Prime 5 := by decide
    by_cases rem : v%5=0
    · have cop := prime.coprime_iff_not_dvd.mpr (show ¬ 5 ∣ v-3 by omega)
      exact ⟨v-3,5,by omega,cop.symm,Or.inr (by omega)⟩
    · have cop := prime.coprime_iff_not_dvd.mpr (show ¬ 5 ∣ v-15 by omega)
      exact ⟨v-15,25,by omega,(cop.pow_left 2).symm,Or.inr (by omega)⟩
  have lim : m%5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases r : m%5
  · omega
  · apply short_three (t:=27) (by decide) <;> omega
  · apply short_three (t:=9) (by decide) <;> omega
  · apply short_three (t:=1) (by decide) <;> omega
  · apply short_three (t:=3) (by decide) <;> omega

theorem eventual {w : ℕ} (large : 272 ≤ w) : possible w := by
  let L := w-2
  have form : w=L+2 := by dsimp [L]; omega
  have size : 270 ≤ L := by dsimp [L]; omega
  rw [form]
  by_cases div : 3 ∣ L
  · obtain ⟨m,eq⟩ := div
    rw [eq]
    exact inside_three (by omega)
  · exact outside_three size (by omega)

def test (w : ℕ) : Bool :=
  (List.range (w/15+1)).any (fun k => [4,9].any (fun q =>
    let t := (w-(2+15*k))/q
    decide (0 < k ∧ Nat.Coprime k t ∧ w=2+15*k+q*t)))

theorem test_correct (w : ℕ) : test w=true ↔ possible w := by
  simp only [test,List.any_eq_true,List.mem_range,List.mem_cons,List.not_mem_nil,or_false,decide_eq_true_eq]
  constructor
  · rintro ⟨k,_,q,h,hk,cop,eq⟩
    rcases h with rfl|rfl
    · exact ⟨k,_,hk,cop,Or.inl eq⟩
    · exact ⟨k,_,hk,cop,Or.inr eq⟩
  · rintro ⟨k,t,hk,cop,h|h⟩
    · refine ⟨k,by omega,4,Or.inl rfl,hk,?_,?_⟩
      · rwa [show (w-(2+15*k))/4=t by omega]
      · omega
    · refine ⟨k,by omega,9,Or.inr rfl,hk,?_,?_⟩
      · rwa [show (w-(2+15*k))/9=t by omega]
      · omega

def missing : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,22,23,24,27,28,30,31,
   32,34,38,39,40,42,43,46,47,48,50,54,58,64,70,72,78,88,94,102,118,128]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem small_table : ∀ w : Fin 272, test w.val=decide (w.val∉missing) := by decide

theorem complement (w : ℕ) : possible w ↔ w∉missing := by
  by_cases small : w < 272
  · rw [← test_correct,small_table ⟨w,small⟩,decide_eq_true_eq]
  · have out : w∉missing := by
      intro h
      have bound : ∀ p∈missing, p ≤ 128 := by decide
      have := bound _ h
      omega
    exact ⟨fun _ => out,fun _ => eventual (by omega)⟩

theorem conductor : (¬ possible 128) ∧ ∀ w : ℕ, 129 ≤ w → possible w := by
  constructor
  · rw [complement]; decide
  · intro w hw
    apply (complement w).mpr
    intro hit
    have bound : ∀ p∈missing, p ≤ 128 := by decide
    have := bound _ hit
    omega

end ElevenWidthArithmetic
