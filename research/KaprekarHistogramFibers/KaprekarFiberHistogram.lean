import KaprekarFiberReadback
import KaprekarImageUniqueness

/-! Relate output words with prescribed digit counts to the fibers of the gap-label map. -/
namespace KaprekarFiberHistogram
open KaprekarRawGaps KaprekarFiberWords KaprekarFiberReadback KaprekarImageCodes KaprekarImageGaps
open KaprekarWidth KaprekarHistograms

def look (b : ℕ) (pad : Bool) (y : List ℤ) := hist b (if pad then y else trim y)
def fiber (b : ℕ) (pad : Bool) (w : ℕ) (histogram : Hist b) :=
  {y : List ℤ | y∈outputs b w ∧ look b pad y=histogram}
def codeFiber (b w : ℕ) (c : Code) := {p : Code | rawOk b w p ∧ classify b p=c}

private theorem one_fold {b a : ℕ} (hb : 2≤b) (pa : 1≤a) (ab : a<b) (pad : Bool) (z : ℕ) :
    oneValue b pad a z=solo b pad (fold b (a-1))+z • u b (top b) := by
  have ht : a-1≤top b := by unfold top; omega
  have comp : top b-(a-1)=b-a := by unfold top; omega
  have eq : fold b (a-1)=0 ↔ a=1 := by unfold fold top; omega
  have normal : pair b (fold b (a-1)) = u b (b-a)+u b (a-1) := by
    rw [pair_fold ht,pair,comp,add_comm]
  cases pad <;> by_cases h : a=1
  · subst a; simp [oneValue,solo,fold,top]
  · simp [oneValue,solo,h,eq,normal]
  · subst a; simp [oneValue,solo,fold,pair,top,add_comm]
  · simp [oneValue,solo,normal]

private theorem mark_labels {b a d : ℕ} (d1 : 1≤d) (da : d≤a) (ab : a<b) :
    marks b (b-label b a) (label b d)=marks b a d := by
  simp only [label,marks,Nat.min_def]
  split_ifs <;> unfold top <;>
    simp only [show b-(b-a)=a by omega,
      show b-1-(b-d)=d-1 by omega,show b-d-1=b-1-d by omega] <;> ac_rfl


private theorem one_shape (b w a : ℕ) : display b w (.one a) =
    (((b:ℤ)-a) :: List.replicate (w-2) ((b:ℤ)-1)) ++ [(a:ℤ)-1] := by
  simp [display,render,gaps,KaprekarDigits.output]

private theorem many_shape (b w a d : ℕ) (qs : Multiset ℕ) :
    let l := (qs.sort (·≥·)).map (Nat.cast : ℕ → ℤ)
    display b w (.many a d qs)=
      KaprekarDigits.output b a d (l++[(d:ℤ)]) (l.reverse++[(a:ℤ)]) (w-2*(qs.card+2)) := by
  simp [display,render,gaps,Nat.add_assoc]

private theorem reverse_hist (b : ℕ) (l : List ℤ) : hist b l.reverse=hist b l := by ext j; simp [hist]

private theorem middle (b : ℕ) (l : List ℕ) (h : ∀ p∈l,p<b) :
    hist b (l.map Nat.cast)+hist b (l.map (fun p : ℕ => (b:ℤ)-1-(p:ℤ)))=mass b l := by
  induction l with
  | nil => simp [mass]
  | cons p t ih =>
    have p0 := h p (by simp)
    have eq : (b:ℤ)-1-p=(top b-p:ℕ) := by unfold top; omega
    have tail := ih (fun p hp => h p (by simp [hp]))
    simp only [List.map_cons,cons_hist]
    rw [← Multiset.cons_coe]
    rw [show mass b (p ::ₘ (t:Multiset ℕ))=pair b p+mass b t by simp [mass],← tail,pair,eq]
    unfold u; abel

private theorem many_value {b w a d : ℕ} (hb : 2≤b) (pad : Bool) (qs : Multiset ℕ)
    (pd : 1≤d) (da : d≤a) (ab : a<b) (range : ∀ p∈qs,d≤p ∧ p≤a) :
    look b pad (display b w (.many a d qs))=manyValue b a d qs (w-2*(qs.card+2)) := by
  let l := qs.sort (·≥·)
  let t := l.map (Nat.cast : ℕ → ℤ)
  let z := w-2*(qs.card+2)
  let y := KaprekarDigits.output b a d (t++[(d:ℤ)]) (t.reverse++[(a:ℤ)]) z
  have eq : display b w (.many a d qs)=y := many_shape ..
  have norm : trim y=y := by
    change trim (KaprekarDigits.output _ _ _ _ _ _)=_
    unfold KaprekarDigits.output
    rw [← List.cons_append (a:=(d:ℤ)-1) (as:=t.reverse) (bs:=[(a:ℤ)]),← List.append_assoc]
    simp [trim,show a≠0 by omega,y,KaprekarDigits.output]
  have hd : look b pad (display b w (.many a d qs))=hist b y := by rw [eq]; cases pad <;> simp [look,norm]
  have eqt : (t.map (fun x => (b:ℤ)-1-x))=l.map (fun p : ℕ => (b:ℤ)-1-(p:ℤ)) := by simp [t,List.map_map]
  have hm := middle b l (fun p hp => ((range p ((Multiset.mem_sort (·≥·)).mp hp)).2).trans_lt ab)
  have castQ : (l : Multiset ℕ)=qs := Multiset.sort_eq ..
  rw [castQ] at hm
  rw [hd]
  simp only [y,KaprekarDigits.output,List.map_append,List.map_cons,List.map_nil,append_hist,cons_hist,
    nil_hist,add_zero,replicate_hist,reverse_hist,eqt,manyValue,marks,u,← hm]
  have h1 : (b:ℤ)-a=(b-a:ℕ) := by omega
  have h2 : (b:ℤ)-1-d=(top b-d:ℕ) := by unfold top; omega
  have h3 : (d:ℤ)-1=(d-1:ℕ) := by omega
  have h4 : (b:ℤ)-1=(top b:ℕ) := by unfold top; omega
  simp only [h1,h2,h3]
  simp only [h4,t,z]; abel

private theorem one_value {b w a : ℕ} (hb : 2≤b) (pad : Bool) (pa : 1≤a) (ab : a<b) :
    look b pad (display b w (.one a))=oneValue b pad a (w-2) := by
  rw [one_shape]
  have h1 : (b:ℤ)-a=(b-a:ℕ) := by omega
  have h2 : (a:ℤ)-1=(a-1:ℕ) := by omega
  have h3 : (b:ℤ)-1=(top b:ℕ) := by unfold top; omega
  cases pad with
  | true =>
    simp only [look,if_true,append_hist,cons_hist,replicate_hist,nil_hist,add_zero,
      oneValue,Bool.not_true,Bool.false_and,Bool.false_eq_true,if_false,h1,h2,h3,u]
    abel
  | false =>
    by_cases one : a=1
    · subst a
      have eq : ((((b:ℤ)-1) :: List.replicate (w-2) ((b:ℤ)-1)) ++ [(1:ℤ)-1])=shortWord b (w-2) := by
        simp [shortWord,List.replicate_succ]
      rw [look,if_neg Bool.false_ne_true,Nat.cast_one,eq,trim_short (by exact_mod_cast hb) _,replicate_hist,h3]
      simp only [oneValue,beq_self_eq_true,Bool.not_false,Bool.true_and,if_true,add_zero,top,u,add_nsmul,one_nsmul]
      abel
    · have nz : (a:ℤ)-1≠0 := by omega
      have norm (l : List ℤ) (d : ℤ) (h : d≠0) : trim (l++[d])=l++[d] := by simp [trim,h]
      rw [look,if_neg Bool.false_ne_true,norm _ _ nz]
      simp only [append_hist,cons_hist,replicate_hist,nil_hist,add_zero,oneValue,Bool.not_false,
        Bool.true_and,beq_iff_eq,if_neg one,u,h1,h2,h3]
      abel

theorem classify_display {b w : ℕ} (hb : 2≤b) (pad : Bool) {p : Code} (ok : rawOk b w p) :
    look b pad (display b w p)=value b pad w (classify b p) := by
  cases p with
  | flat => cases pad <;> simp [display,gaps,render,look,trim,classify,value,flatValue,replicate_hist,u]
  | one a => exact (one_value hb pad ok.1 ok.2.1).trans (one_fold hb ok.1 ok.2.1 pad _)
  | many a d qs =>
    obtain ⟨pd,da,ab,range,_⟩ := ok
    rw [many_value hb pad qs pd da ab range]
    have mapped : mass b (qs.map (fold b))=mass b qs := by
      simp only [mass,Multiset.map_map]
      apply congrArg Multiset.sum
      apply Multiset.map_congr rfl
      intro j hj; exact pair_fold (b:=b) (p:=j) (by have := range j hj; unfold top; omega)
    simp only [manyValue,classify,value,mark_labels pd da ab,mapped,Multiset.card_map]

theorem fiber_bijection {b w : ℕ} (hb : 2≤b) (pad : Bool) {c : Code} (valid : admissible b w c) :
    Set.BijOn (display b w) (codeFiber b w c) (fiber b pad w (value b pad w c)) := by
  have total := display_bijective hb w
  refine ⟨fun p hp => ⟨total.mapsTo hp.1,(classify_display hb pad hp.1).trans (congrArg _ hp.2)⟩,
    total.injOn.mono (fun _ h => h.1),?_⟩
  intro y hy
  obtain ⟨p,ok,rfl⟩ := total.surjOn hy.1
  have eq := (classify_display hb pad ok).symm.trans hy.2
  exact ⟨p,⟨ok,KaprekarImageUniqueness.injective hb pad (classify_ok hb ok) valid eq⟩,rfl⟩

end KaprekarFiberHistogram
