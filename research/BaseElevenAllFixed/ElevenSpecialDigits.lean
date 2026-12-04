import ElevenFixedCount

/-! Closed digit expansions of every special fixed point, in most significant first order. -/
namespace ElevenSpecialDigits
open KaprekarDigits KaprekarWidth KaprekarNatural NinePairs NestedKaprekarBands
open KaprekarFixedBalance KaprekarBandRealization ElevenSpecialNumbers ElevenAllFixed

abbrev run (n : ℕ) (d : ℤ) := List.replicate n d

def display : Index → List ℤ
  | .two => [3,7]
  | .four k => [7]++run k 6++[4,3]++run k 2++[1]++run (k+1) 8++[7,6]++run (k+1) 4
  | .nine u => run (u+1) 9++run (u+1) 7++run (u+1) 5++run u 2++[1]++
      run (u+1) 10++run (u+1) 8++run (u+1) 5++run (u+1) 3++run u 1++[2]

private theorem subtract (ix : Index) (rs : List Band) (m : ℤ) (z : ℕ)
    (word : inputWord ix=source m z rs) (nest : nested m 1 10 rs)
    {a d : ℤ} {p q : List ℤ} (front : gaps rs=a::p) (back : (gaps rs).reverse=d::q) :
    digits 11 (point ix)=output 11 a d p q z := by
  obtain ⟨bound,ord,hp⟩ := ordered_source m z rs nest
  have same := fixed_word (by decide : 2 ≤ 11) (properties ix).2.1
  have h := same.symm.trans (fixed_perm _ (properties ix).1)
  rw [h,word]
  have v : valid 11 (source m z rs) := by
    intro e he
    have := bound e he
    omega
  exact fixed_of_peel (by decide) v (List.Perm.refl _) ord (front ▸ hp) (front ▸ back)

theorem displayed (ix : Index) : (digits 11 (point ix)).reverse=display ix := by
  cases ix with
  | two => decide +kernel
  | four k =>
    let p := run k 6 ++ [4,3] ++ run (k+1) 2
    let q := run k 2 ++ [3,4] ++ run k 6 ++ [7]
    have front : gaps (bandsFour k)=7::p := by simp [p,bandsFour,gaps,run,List.append_assoc]
    have back : (gaps (bandsFour k)).reverse=2::q := by
      simp only [front,p,List.reverse_cons,List.reverse_append,List.reverse_replicate,run]
      rw [List.replicate_succ]
      simp [q,run,List.append_assoc]
    rw [subtract (.four k) (bandsFour k) 4 0 rfl (by norm_num [nested,bandsFour]) front back]
    simp [output,p,q,display,run,List.append_assoc,List.replicate_succ' (a:=(4:ℤ))]
  | nine u =>
    let p := run u 9 ++ run (u+1) 7 ++ run (u+1) 5 ++ run (u+1) 2
    let q := run u 2 ++ run (u+1) 5 ++ run (u+1) 7 ++ run (u+1) 9
    have front : gaps (bandsNine (u+1))=9::p := by
      simp [bandsNine,gaps,p,run,List.replicate_succ (a:=(9:ℤ)),List.append_assoc]
    have back : (gaps (bandsNine (u+1))).reverse=2::q := by
      simp only [bandsNine,gaps,List.reverse_append,List.reverse_replicate,List.reverse_nil,
        List.nil_append]
      norm_num only
      rw [List.replicate_succ (a:=(2:ℤ))]
      simp [q,run,List.append_assoc]
    rw [subtract (.nine u) (bandsNine (u+1)) 5 (u+1) rfl (by norm_num [nested,bandsNine]) front back]
    simp [output,p,q,display,run,List.append_assoc]

theorem special_expansion (n : ℕ) : specialFixed n ↔
    ∃! ix : Index, (digits 11 n).reverse=display ix := by
  have eq (i : Index) : (digits 11 n).reverse=display i ↔ n=point i := by
    rw [← displayed]
    constructor
    · intro h
      apply digits_injective (b:=11)
      simpa using congrArg List.reverse h
    · rintro rfl; rfl
  simp_rw [eq]
  exact special_iff n

end ElevenSpecialDigits
