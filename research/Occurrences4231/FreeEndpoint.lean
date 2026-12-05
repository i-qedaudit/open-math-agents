import MarkSplit

/-! The remaining excursions form the strictly positive tail of a free walk.
A cut after r+1 residual blocks reconstructs the two marked meanders. -/

namespace FreeEndpoint
open WalkCode MarkSplit

def positive (b : Bridge) : List Exc → State
  | [] => ⟨b,.ground⟩
  | t::ts => ⟨b,.away true t ts⟩

def tail (v : State) : List Exc :=
  match v.frame with
  | .away true t ts => t::ts
  | _ => []

theorem positive_bridge (b : Bridge) (ts : List Exc) : (positive b ts).bridge=b := by
  cases ts <;> rfl

theorem positive_tail (b : Bridge) (ts : List Exc) : tail (positive b ts)=ts := by
  cases ts <;> rfl

theorem positive_length (b : Bridge) (ts : List Exc) :
    (emit (positive b ts)).length = (bridgeWord b).length+total ts+ts.length := by
  cases ts with
  | nil => simp [positive,emit,total]
  | cons t ts => simp [positive,emit,stack_length,total_cons]; omega

theorem positive_net (b : Bridge) (ts : List Exc) : net (emit (positive b ts)) = ts.length := by
  cases ts <;> simp [positive,emit_net,val]

theorem positive_of_net {v : State} (h : 0 < net (emit v)) : positive v.bridge (tail v) = v := by
  rcases v with ⟨b,f⟩
  cases f with
  | ground => simp [emit_net] at h
  | away s t ts =>
    cases s <;> simp_all [emit_net,val,positive,tail]
    omega

def forward (p : Packed) := emit (positive p.bridge (p.left++p.right))

def backward (r : ℕ) (w : Word) : Packed :=
  let v := read w
  ⟨v.bridge,(tail v).take (r+1),(tail v).drop (r+1)⟩

theorem length_forward (p : Packed) : (forward p).length = span (restore p) := by
  rw [forward,positive_length,total_append,List.length_append,span_restore]; omega

theorem net_forward {r : ℕ} {p : Packed} (h : balanced r p) :
    net (forward p) = 2*(r:ℤ)+2 := by
  obtain ⟨hl,hr⟩ := h
  rw [forward,positive_net,List.length_append,hl,hr]; push_cast; ring

theorem backward_forward {r : ℕ} {p : Packed} (h : balanced r p) : backward r (forward p)=p := by
  obtain ⟨hl,_⟩ := h
  unfold backward forward
  simp only [read_emit,positive_bridge,positive_tail,← hl,List.take_left,List.drop_left]

theorem forward_backward {r : ℕ} {w : Word} (h : net w = 2*(r:ℤ)+2) : forward (backward r w)=w := by
  have pos : 0 < net (emit (read w)) := by rw [emit_read,h]; omega
  simp only [forward,backward,List.take_append_drop,positive_of_net pos,emit_read]

theorem backward_balanced {r : ℕ} {w : Word} (h : net w = 2*(r:ℤ)+2) : balanced r (backward r w) := by
  have pos : 0 < net (emit (read w)) := by rw [emit_read,h]; omega
  have ht := positive_net (read w).bridge (tail (read w))
  rw [positive_of_net pos,emit_read,h] at ht
  simp [balanced,backward]; omega

def endpoint (m r : ℕ) := { w : Word // w.length=2*m+2 ∧ w.count false=m-r }
def marked (m r : ℕ) := { v : Raw // valid r v ∧ span v=2*m+2 }

theorem endpoint_net {m r : ℕ} (hr : r ≤ m) (w : endpoint m r) : net w.val=2*(r:ℤ)+2 := by
  obtain ⟨w,hl,hd⟩ := w
  have h := count_letters w
  change net w = 2*(r:ℤ)+2
  unfold net; omega

def equivalence (m r : ℕ) (hr : r ≤ m) : marked m r ≃ endpoint m r where
  toFun v := ⟨forward (peel v.val),by
    have hp := balanced_peel v.property.1
    have hl : (forward (peel v.val)).length=2*m+2 := by
      rw [length_forward,restore_valid v.property.1,v.property.2]
    have hn := net_forward hp
    have hc := count_letters (forward (peel v.val))
    exact ⟨hl,by unfold net at hn; omega⟩⟩
  invFun w := ⟨restore (backward r w.val),by
    have hn := endpoint_net hr w
    exact ⟨(valid_restore _ _).mpr (backward_balanced hn),by
      rw [← length_forward,forward_backward hn,w.property.1]⟩⟩
  left_inv v := by
    apply Subtype.ext
    exact (congrArg restore (backward_forward (balanced_peel v.property.1))).trans
      (restore_valid v.property.1)
  right_inv w := by
    apply Subtype.ext
    change forward (peel (restore (backward r w.val))) = _
    rw [peel_restore,forward_backward (endpoint_net hr w)]

end FreeEndpoint
