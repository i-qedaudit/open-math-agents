import KaprekarFiberWords

/-! Recover the unreflected gaps from the low half of the output digits. -/
namespace KaprekarFiberReadback
open KaprekarDigits KaprekarRawGaps KaprekarFiberWords KaprekarImageCodes

def recover (b w : ℕ) : List ℤ → List ℕ
  | [] => []
  | c::low => if c=0 then [] else ((b:ℤ)-c).toNat ::
      (((low.take (w/2-1)).filter (fun d => d != (b:ℤ)-1)).map (fun d => ((b:ℤ)-1-d).toNat))

private theorem take_middle {α : Type*} (l r : List α) (a : α) (z k : ℕ) (bound : k≤z) :
    (l ++ List.replicate z a ++ r).take (l.length+k)=l++List.replicate k a := by
  rw [List.append_assoc,List.take_length_add_append,List.take_append_of_le_length (by simpa using bound)]
  simp [Nat.min_eq_left bound]

theorem read_render (b w : ℕ) (g : List ℕ) (ok : allowed b w g) :
    recover b w (render b (w-2*g.length) g)=g := by
  cases g with
  | nil =>
    cases w <;> simp [render,recover,List.replicate_succ]
  | cons a t =>
    let lo := t.map (fun p : ℕ => (b:ℤ)-1-p)
    let z := w-2*(t.length+1)
    let k := w/2-1-t.length
    have cap := ok.2.2
    simp only [List.length_cons] at cap
    have bound : k≤z := by unfold k z; omega
    have sz : w/2-1=lo.length+k := by simp only [lo,List.length_map,k]; omega
    have pos := ok.2.1 a (by simp)
    have nonzero : (b:ℤ)-a≠0 := by omega
    have recov : lo.filter (fun d => d != (b:ℤ)-1)=lo := by
      apply List.filter_eq_self.mpr
      intro d hd; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hd
      have h := (ok.2.1 p (by simp [hp])).1
      simp only [bne_iff_ne]; omega
    have filtered : (List.replicate k ((b:ℤ)-1)).filter (fun d => d != (b:ℤ)-1)=[] := by
      simp
    have low_eq : (t.map (Nat.cast : ℕ → ℤ)).map (fun x => (b:ℤ)-1-x)=lo := by simp [lo,List.map_map]
    simp only [render,output,List.cons_append,recover,if_neg nonzero,low_eq,List.length_cons]
    rw [sz,take_middle lo _ _ z k bound,List.filter_append,recov,filtered,List.append_nil]
    congr 1
    · omega
    · simp [lo,List.map_map,Function.comp_def]

theorem display_bijective {b : ℕ} (hb : 2≤b) (w : ℕ) :
    Set.BijOn (display b w) {c | rawOk b w c} (outputs b w) := by
  refine ⟨fun c hc => (code_range hb w _).mpr ⟨c,hc,rfl⟩,?_,?_⟩
  · intro c hc d hd eq
    apply gaps_injective
    exact (read_render b w _ (allowed_gaps hc)).symm.trans
      ((congrArg (recover b w) eq).trans (read_render b w _ (allowed_gaps hd)))
  · intro y hy; exact (code_range hb w _).mp hy

end KaprekarFiberReadback
