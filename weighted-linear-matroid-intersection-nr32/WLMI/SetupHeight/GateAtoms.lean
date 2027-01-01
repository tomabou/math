import WLMI.SetupHeight.GaussFast
import WLMI.Extension.Products

/-! # Rational traces of the core routines used by the dynamic scalar gates -/
noncomputable section
namespace WLMI.GateBits
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.Twin (tree)
open WLMI.PivotBits.TraceCheck
variable {k n m t : ℕ} {x : V} {a b : Twin.Tree}

set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def Entries (k : ℕ) (x : V) := ∀ i, Small k (x.read i)

theorem read_small {i : Twin.Tree} {n : ℕ} (h : Entries k (out a x)) :
    Small k (out (.seq (.pair a i) (.atom (.read n))) x) := by
  simp only [out_seq,out_pair,out_atom,Twin.Instruction.apply,Twin.Value.fst,Twin.Value.snd]
  exact h _

theorem leftVec (m n : ℕ) (hc : Cells k x.fst ∨ Entries k x.snd) :
    OK k (tree (Delay.leftVec (K:=ℚ) (m:=m) (n:=n)).program) x := by
  apply table; intro i
  apply sigma; intro j
  rcases hc with h|h
  · apply times
    · rfl
    · exact free rfl
    · apply cell
      simplifyOut
      exact h
  · apply times_right
    · exact free rfl
    · exact free rfl
    · apply read_small
      simplifyOut
      exact h

theorem chosen (m n : ℕ) (hc : Cells k x.fst) :
    OK k (tree (Gauss.chosenCode (K:=ℚ) (m:=m) (n:=n)).program) x := by
  apply table; intro i
  apply branch
  · apply seq
    · apply sigma; intro j
      apply times_right
      · exact free rfl
      · exact free rfl
      · apply cell
        simplifyOut
        exact hc
    · exact free rfl
  · exact free rfl
  · exact free rfl

theorem inverse (E : Gauss.Rect ℚ n n t) (hx : Cells k x)
    (he : OK k (tree E.code.program) x) :
    OK k (tree (Flag.invCode E).program) x := by
  apply opt
  · apply seq
    · exact pair (free rfl) he
    apply branch
    · apply seq
      · apply chosen
        simplifyOut
        exact hx
      · exact free rfl
    · exact free rfl
    · exact free rfl
  · exact free rfl
  · exact fun _ _ => free rfl

theorem stream_all (ha : OK k a x)
    (hb : ∀ y, OK k b (.prod x y)) : OK k (.stream n a b) x := by
  let f := fun y => Journal.bind (observe b (.prod x y)) fun p => Journal.done (p.fst,p.snd)
  have hs (m : ℕ) (y : V) :
      ∀ z ∈ (Journal.stream f m y).events, charge z.1 z.2 ≤ 2^k := by
    induction m generalizing y with
    | zero => simp [Journal.stream,ev_delay,Journal.events]
    | succ m ih =>
      intro z hz
      rw [Journal.stream,ev_delay,events_bind,events_bind,Journal.events,
        List.append_nil,List.mem_append] at hz
      rcases hz with h|h
      · exact hb y z h
      · rw [events_bind,Journal.events,List.append_nil] at h
        exact ih _ z h
  intro e he
  unfold ev at he
  rw [observe,events_bind,ev_delay,events_bind,Journal.events,List.append_nil,
    List.mem_append] at he
  exact he.elim (ha e) (hs n _ e)

theorem action (n : ℕ) (hx : Cells k x.fst) :
    OK k (tree (Uniform.actCode (K:=ℚ) n).program) x := by
  apply seq
  · apply stream_all
    · exact free rfl
    intro y
    apply pair
    · exact free rfl
    apply seq
    · exact free rfl
    apply leftVec
    left
    simplifyOut
    exact hx
  · exact free rfl

end WLMI.GateBits
end
