import Rank2.Internal.Survival

/-! Updating the zero point and the nonzero witness under a common
choice of the next coordinate. Only one chart is needed at the latter
point, and one chart per parent edge at the former. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree)
open Surface ChartPoly

variable {m : ℕ} {s : Support m} {T : Tree s} {K : Type} [Field K] [DecidableEq K]
    {a : Left m K} {B S W : Mid m K} {b : Right m K} {r : Fin m} {x t : K}
    {M N : Surface m K} {u v : Fin m → K}

def payloads (p : Fin m → Fin m) (r : Fin m) (M N : Surface m K)
    (u v : Fin m → K) : Option (Fin m) → Payload K
  | none => (v r,N.chart r r r)
  | some i => (u r,M.chart r (p i) i)

def Protected (p : Fin m → Fin m) (r : Fin m) (M N : Surface m K)
    (u v : Fin m → K) (t : K) : Prop :=
  ∀ i, Survives (payloads p r M N u v i).2 (payloads p r M N u v i).1 t

theorem Protected.lower (h : Protected T.parent r M N u v t) (i : Fin m) :
    Survives (M.chart r (T.parent i) i) (u r) t := h (.some i)
theorem Protected.upper (h : Protected T.parent r M N u v t) :
    Survives (N.chart r r r) (v r) t := h none

theorem Protected.live (h : Protected T.parent r M N u v t) (hl : Forest.Live s M.rhs) :
    Forest.Live s (M.update r (t-u r)).rhs := by
  intro i hi he
  apply hl i hi
  ext p j
  cases j
  by_contra hn
  have hh := (h.lower i).column p hn
  rw [chart_update] at hh
  exact hh (congrFun (congrFun he p) ())

theorem Protected.oriented (h : Protected T.parent r M N u v t) (ho : T.Oriented M.mid M.rhs) :
    T.Oriented (M.update r (t-u r)).mid (M.update r (t-u r)).rhs := by
  intro i hi hn
  have hh := ho i hi hn
  simp only [orient_eq] at hh ⊢
  have h₁ := (h.lower i).forward hh.1
  have h₂ := (h.lower i).backward hh.2
  rw [chart_update,chart_forward] at h₁
  rw [chart_update,chart_backward] at h₂
  exact ⟨h₁,h₂⟩

theorem Protected.domain (h : Protected T.parent r M N u v t) (hs : Safe T M.mid M.rhs) :
    Domain T M.mid M.rhs r (t-u r) := by
  have hd := (h.lower T.root).regular
  rw [chart_det,det_iff] at hd
  refine ⟨hd,?_⟩
  have hs' : Safe T (M.update r (t-u r)).mid (M.update r (t-u r)).rhs :=
    ⟨h.live hs.live,h.oriented hs.edges⟩
  have hm : M = shape M.out M.lhs M.mid M.rhs := by ext i j; cases i <;> cases j <;> rfl
  have he : M.update r (t-u r) =
      shape (M.out + (M.lhs*step M.mid r (t-u r)*M.rhs) () ())
        (moveL M.mid (step M.mid r (t-u r)) M.lhs) (moved M.mid r (t-u r))
        (Bridge.rhs M.mid M.rhs r (t-u r)) := by
    calc
      _ = (shape M.out M.lhs M.mid M.rhs).update r (t-u r) := congrArg (fun E => Surface.update E _ _) hm
      _ = _ := update_eq (of_regular hd) _ _ _
  rw [he] at hs'
  exact hs'

theorem Protected.new_witness
    (h : Protected T.parent r M (point a B S b) u v t)
    (hr : Resolves B (scales v) S) (hw : Witness a B b v) :
    Witness a B b (Function.update v r t) := by
  have hd := h.upper.regular
  rw [chart_det,det_iff] at hd
  have ht := of_regular hd
  have hv : (point a B S b).out ≠ 0 := by
    change (a*S*b) () () ≠ 0
    intro e
    apply hw.2
    rw [hr.res_eq]
    ext i j
    cases i; cases j; exact e
  have he := h.upper.scalar hv
  rw [chart_update,update_point ht] at he
  have hh := update_resolves hr ht
  exact ⟨hh.regular,fun e => he (by rw [hh.res_eq] at e; exact congrFun (congrFun e ()) ())⟩

theorem Duel.protected (h : Duel T a B b u v S)
    (hr : Resolves B (scales v) W)
    (hp : Protected T.parent r (point a B S b) (point a B W b) u v t) :
    Domain T (advance B S) (moveR B S b) r (t-u r) ∧
      Witness a B b (Function.update v r t) :=
  ⟨hp.domain h.lower.safe,hp.new_witness hr h.upper⟩

end Rank2.Internal.Bridge
