import KaprekarIntervalWords

/-! Nonnegative source and ordinary-output contributions of marked end pairs. -/
namespace KaprekarIntervalWeights
open KaprekarHistograms KaprekarIntervalWords KaprekarDigits KaprekarWidth
abbrev Both (b : ℕ) := Hist b × Hist b

def source {b : ℕ} (e : Edge b) := unit b (digit e.1) + unit b (digit e.2)
def center {b : ℕ} (m : Fin b) : Both b := (unit b (digit m),unit b ((b:ℤ)-1))
def inner {b : ℕ} (e : Edge b) : Both b :=
  (source e, unit b (gap e) + unit b ((b:ℤ)-1-gap e))
def marked {b : ℕ} (o i : Edge b) : Both b :=
  (source o + source i,
    unit b ((b:ℤ)-gap o)+unit b ((b:ℤ)-1-gap i)+unit b (gap i-1)+unit b (gap o))
def single {b : ℕ} (e : Edge b) : Both b :=
  (source e,unit b ((b:ℤ)-gap e) + if gap e=1 then 0 else unit b (gap e-1))

def observation (b : ℕ) (w : List ℤ) : Both b := (hist b w, hist b (ordinary b w))

def paddedObservation (b : ℕ) (w : List ℤ) : Both b := (hist b w, hist b (fixed b w))
def paddedSingle {b : ℕ} (e : Edge b) : Both b :=
  (source e,unit b ((b:ℤ)-gap e) + unit b (gap e-1))

private theorem hist_sum (b : ℕ) (w : List ℤ) : hist b w=(w.map (unit b)).sum := by
  induction w with
  | nil => simp
  | cons a w ih => simp [cons_hist,ih]

private theorem source_sum {b : ℕ} (m : Fin b) (z : ℕ) (es : List (Edge b)) :
    hist b (word m z es) = (es.map source).sum + z • unit b (digit m) := by
  induction es with
  | nil => simp [word,replicate_hist]
  | cons e es ih =>
    simp only [word,cons_hist,append_hist,ih,nil_hist,add_zero,List.map_cons,List.sum_cons,source]
    abel

private theorem inner_coordinates {b : ℕ} (es : List (Edge b)) :
    ((es.map inner).sum).1=(es.map source).sum ∧ ((es.map inner).sum).2 =
      (es.map (fun e => unit b (gap e))).sum + (es.map (fun e => unit b ((b:ℤ)-1-gap e))).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,Prod.fst_add,Prod.snd_add,ih.1,ih.2]
    constructor
    · rfl
    · simp only [inner]; ac_rfl

theorem flat {b : ℕ} (hb : 2≤b) (m : Fin b) (z : ℕ) :
    observation b (word m z []) = z • (unit b (digit m), (0 : Hist b)) := by
  simp [observation,word,ordinary,flat_fixed (by exact_mod_cast hb : 2≤(b:ℤ)),trim,replicate_hist]

theorem one {b : ℕ} (hb : 2≤b) (m : Fin b) (z : ℕ) (e : Edge b) (ok : good m [e]) :
    observation b (word m z [e])=single e + z • center m := by
  obtain ⟨ord,peel⟩ := build z ok
  have raw := fixed_of_peel (by exact_mod_cast hb : 2≤(b:ℤ)) (valid_word m z [e])
    (List.Perm.refl _) ord (show Peel _ [gap e] z from peel) (by rfl : [gap e].reverse=gap e::[])
  have inc := (ok.2 e (by simp)).1
  have pos : 0<gap e := sub_pos.mpr inc
  apply Prod.ext
  · simp [observation,source_sum,single,center]
  · change hist b (trim (fixed b (word m z [e]))) = _
    rw [raw]
    by_cases eq : gap e=1
    · have special : output (b:ℤ) (gap e) (gap e) [] [] z=shortWord b z := by
        simp [eq,output,shortWord,List.replicate_succ]
      rw [special,trim_short (by exact_mod_cast hb),replicate_hist]
      simp [single,center,eq,add_mul,add_comm]
    · have top : gap e-1≠0 := by omega
      have normal : trim (output (b:ℤ) (gap e) (gap e) [] [] z)=
          output (b:ℤ) (gap e) (gap e) [] [] z := by simp [output,trim,top]
      rw [normal]
      simp [single,center,eq,output,append_hist,cons_hist,replicate_hist]
      abel

theorem padded_flat {b : ℕ} (hb : 2≤b) (m : Fin b) (z : ℕ) :
    paddedObservation b (word m z []) = z • (unit b (digit m),unit b 0) := by
  simp [paddedObservation,word,flat_fixed (by exact_mod_cast hb : 2≤(b:ℤ)),replicate_hist]

theorem padded_one {b : ℕ} (hb : 2≤b) (m : Fin b) (z : ℕ) (e : Edge b) (ok : good m [e]) :
    paddedObservation b (word m z [e])=paddedSingle e + z • center m := by
  obtain ⟨ord,peel⟩ := build z ok
  have raw := fixed_of_peel (by exact_mod_cast hb : 2≤(b:ℤ)) (valid_word m z [e])
    (List.Perm.refl _) ord (show Peel _ [gap e] z from peel) (by rfl : [gap e].reverse=gap e::[])
  apply Prod.ext
  · simp [paddedObservation,source_sum,paddedSingle,center]
  · simp [paddedObservation,raw,output,append_hist,cons_hist,replicate_hist,paddedSingle,center]
    abel

private theorem output_counts (b : ℕ) (a d : ℤ) (ps : List ℤ) (z : ℕ) :
    hist b (output b a d (ps++[d]) (ps.reverse++[a]) z) =
    unit b ((b:ℤ)-a)+unit b ((b:ℤ)-1-d)+unit b (d-1)+unit b a+
      ((ps.map (unit b)).sum + (ps.map fun p => unit b ((b:ℤ)-1-p)).sum)+z • unit b ((b:ℤ)-1) := by
  simp [hist_sum,output,List.map_map,Function.comp_def]
  abel

private theorem many_both {b : ℕ} (hb : 2≤b) (m : Fin b) (z : ℕ) (o i : Edge b) (es : List (Edge b))
    (ok : good m (o :: (es++[i]))) :
    observation b (word m z (o :: (es++[i]))) = marked o i + (es.map inner).sum + z • center m ∧
    paddedObservation b (word m z (o :: (es++[i]))) = marked o i + (es.map inner).sum + z • center m := by
  obtain ⟨ord,peel⟩ := build z ok
  let ps := es.map gap
  have gaps : ((o :: (es++[i])).map gap)=gap o :: (ps++[gap i]) := by simp [ps]
  have rev : (gap o :: (ps++[gap i])).reverse = gap i :: (ps.reverse++[gap o]) := by simp
  have raw := fixed_of_peel (by exact_mod_cast hb : 2≤(b:ℤ)) (valid_word m z _)
    (List.Perm.refl _) ord (gaps ▸ peel) rev
  have pos : 0<gap o := sub_pos.mpr (ok.2 o (by simp)).1
  have normal : trim (output (b:ℤ) (gap o) (gap i) (ps++[gap i]) (ps.reverse++[gap o]) z)=
      output (b:ℤ) (gap o) (gap i) (ps++[gap i]) (ps.reverse++[gap o]) z := by
    unfold output
    rw [← List.cons_append (a:=gap i-1) (as:=ps.reverse) (bs:=[gap o]), ← List.append_assoc]
    simp [trim,pos.ne']
  have pad : paddedObservation b (word m z (o :: (es++[i]))) = marked o i + (es.map inner).sum + z • center m := by
    apply Prod.ext
    · simp [paddedObservation,source_sum,marked,center,(inner_coordinates es).1]
      abel
    · change hist b (fixed b (word m z (o :: (es++[i])))) = _
      rw [raw,output_counts]
      simp [ps,List.map_map,Function.comp_def,marked,center,(inner_coordinates es).2]
  exact ⟨by simpa only [observation,paddedObservation,ordinary,raw,normal] using pad,pad⟩

theorem many {b : ℕ} (hb : 2≤b) (m : Fin b) (z : ℕ) (o i : Edge b) (es : List (Edge b))
    (ok : good m (o :: (es++[i]))) :
    observation b (word m z (o :: (es++[i]))) = marked o i + (es.map inner).sum + z • center m :=
  (many_both hb m z o i es ok).1

theorem padded_many {b : ℕ} (hb : 2≤b) (m : Fin b) (z : ℕ) (o i : Edge b) (es : List (Edge b))
    (ok : good m (o :: (es++[i]))) :
    paddedObservation b (word m z (o :: (es++[i]))) = marked o i + (es.map inner).sum + z • center m :=
  (many_both hb m z o i es ok).2

end KaprekarIntervalWeights
