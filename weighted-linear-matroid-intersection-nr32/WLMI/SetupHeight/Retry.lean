import WLMI.PivotBits.TraceCertain
import WLMI.Trials.OneCode

/-! # Nonlinear instructions in a sequence of independent trials -/
noncomputable section
namespace WLMI.Setup
open Twin History WeightBits BodyHeight LV WLMI.Uniform PivotBits.TraceCheck
variable {k m n r l : ℕ} {Ω : Type} {x : V} {s : Shape}

def SafeShape (k : ℕ) (s : Shape) (v : V) : Prop :=
  ∀ ξ : s.1.Space, OK k s.2 (.prod v (s.1.load ξ))

theorem SafeShape.mono (h : SafeShape k s x) (hb : k ≤ m) : SafeShape m s x :=
  fun ξ => (h ξ).mono hb

theorem safe_countdown {f : Fin l → V → Journal V}
    (h : ∀ i z, ∀ e ∈ (f i z).events, charge e.1 e.2 ≤ 2^k)
    (m : ℕ) (hm : m ≤ l) (z : V) :
    ∀ e ∈ (Journal.countdown f m hm z).events, charge e.1 e.2 ≤ 2^k := by
  induction m generalizing z with
  | zero => simp only [Journal.countdown,Journal.events,List.not_mem_nil,false_implies,implies_true]
  | succ m ih =>
    intro e he
    rw [Journal.countdown,ev_delay,events_bind,List.mem_append] at he
    exact he.elim (h _ _ e) (ih _ _ e)

theorem safe_fold {a c : Twin.Tree} (ha : OK k a x)
    (hc : ∀ (i : Fin l) z, OK k c (.prod x (.prod (.nat i.val) z))) :
    OK k (.fold l a c) x := by
  intro e he
  unfold ev at he
  rw [observe,ev_delay,Journal.fold,events_bind,List.mem_append] at he
  exact he.elim (ha e) (safe_countdown
    (f:=fun i : Fin l => fun z => observe c (.prod x (.prod (.nat i.val) z))) hc l le_rfl _ e)

theorem safe_step {p : Instance ℚ r n Ω} (h : SafeShape k (code p) x)
    (ξ : Fin l → (draw p.coins).Space) (i : Fin l) (z : V) :
    OK k (tree (LV.step (l:=l) p))
      (.prod (.prod x (.array fun j => (draw p.coins).load (ξ j))) (.prod (.nat i.val) z)) := by
  apply PivotBits.TraceCheck.opt
  · exact free rfl
  · apply PivotBits.TraceCheck.seq
    · exact free rfl
    · have he : out (tree (LV.prepare (K:=ℚ) (X:=Input ℚ r n)
          (Ω:=Ω) (Y:=Output r n) (l:=l)).program)
          (.prod (.prod x (.array fun j => (draw p.coins).load (ξ j))) (.prod (.nat i.val) z)) =
          .prod x ((draw p.coins).load (ξ i)) := by
        change Value.prod x (Value.read i.val
          (.array fun j => (draw p.coins).load (ξ j))) = _
        rw [Value.read,dite_eq_left i.isLt]
      rw [he]
      exact h (ξ i)
  · intro _ _
    exact free rfl

theorem safe_retry {p : Instance ℚ r n Ω} (h : SafeShape k (code p) x)
    {q : Model.Cmd ℚ (Input ℚ r n) (Output r n)}
    (hq : OK k (tree q) x) (l : ℕ) : SafeShape k (code (retry p q l)) x := by
  intro ξ
  apply PivotBits.TraceCheck.opt
  · apply safe_fold
    · exact free rfl
    · exact safe_step h ξ
  · apply PivotBits.TraceCheck.seq
    · exact free rfl
    · exact hq
  · intro _ _
    exact free rfl

end WLMI.Setup
