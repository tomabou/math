import Rank2.Forest.CanvasPatch
import Rank2.Forest.TurnPeak

/-! A separate bank of complementary panels. It is empty in the
batched regime. In the one-at-a-time regime, its transfer-table
entries are stored in exactly the cells requested by the frames. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Space Matrix Code Run Charge Polynomial
open scoped Classical

structure Curtain {m p : ℕ} (Y : Memory m p) {I : Type} [Fintype I] (e : I → Line m) where
  frame : Wire
  pane : Wire
  panels : Stands frame Y e
  cells : Canvas.Display pane Y

namespace Curtain

variable {m p h w k : ℕ} {I T J K : Type} [Fintype I] [Fintype T] [Fintype J] [DecidableEq I]
    [Field K] [DecidableEq K]
    {A : Wire} {Y Z : Memory m p} {e : I → Line m} {q : T → Line m}
    {g : Gauge K} {x : A K} {C D : Mid m K} {b d : Right m K}
    {U : Matrix I (Line m) K} {V : Matrix (I ⊕ T) (Line m) K}
    {s : Curtain Y e} {B : Bool}

abbrev wire (s : Curtain Y e) := Both s.frame s.pane

def Holds (B : Bool) (s : Curtain Y e) (g : Gauge K) (x : s.wire K)
    (U : Matrix I (Line m) K) (C : Mid m K) (h : ℕ) :=
  B = true → Staged g s.panels x.1 U (Renovate.limit m h) ∧
    Canvas.Shows g s.cells x.2 s.panels C (Renovate.limit m h)

def frames (s : Curtain Y e) (v : Code A s.wire) : Stands A Y e :=
  Stands.pull s.panels (.seq v .fst)

def view (s : Curtain Y e) (v : Code A s.wire) : Canvas.Display A Y :=
  fun i => Bank.pull (.seq v .snd) (s.cells i)

theorem Holds.access {v : Code A s.wire} {t : s.wire K}
    (hs : Holds B s g t U C h)
    (hv : Meets (v.run (height g) x) t 0 0) (hb : B = true) :
    Staged g (s.frames v) x U (Renovate.limit m h) ∧
    Canvas.Shows g (s.view v) x (s.frames v) C (Renovate.limit m h) := by
  have hp := hs hb
  have ha : Meets ((Code.seq v .fst).run (height g) x) t.1 0 0 :=
    seq_meets hv ⟨rfl,le_rfl,le_rfl⟩
  have hc : Meets ((Code.seq v .snd).run (height g) x) t.2 0 0 :=
    seq_meets hv ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨hp.1.pull ha,?_⟩
  rintro (_|i) j hj
  · simp at hj
  exact hp.2.pull hc (some i) j hj

def plain (Y : Memory m p) (e : I → Line m) : Curtain Y e :=
  ⟨Flag,Flag,fun _ => Stand.empty _ _ _,fun _ _ _ => .lit false⟩

theorem plain_holds [IsEmpty I] (B : Bool) (Y : Memory m p) (e : I → Line m)
    (g : Gauge K) (U : Matrix I (Line m) K) (C : Mid m K) (h : ℕ) :
    Holds B (plain Y e) g (false,false) U C h := by
  intro _
  refine ⟨fun _ => Stand.empty_ready (fun i => isEmptyElim i.val),?_⟩
  rintro (_|i) j hj
  · simp at hj
  have hh := Canvas.requested_card (plain Y e).panels i
  have ht' : (Canvas.requested (plain Y e).panels (some i)).card = 0 :=
    Nat.eq_zero_of_le_zero (hh.trans (by rw [Fintype.card_eq_zero,mul_zero]))
  exact ((Finset.card_pos.mpr ⟨_,(Finset.mem_product.mp hj).2⟩).ne' ht').elim

def store (v : Renovate.Storage Y e) : Curtain Y e :=
  ⟨v.wire,Canvas.ArrayW (Renovate.load v),Renovate.load v,
    Canvas.openCells (Renovate.load v) .arg⟩

theorem store_holds {v : Renovate.Storage Y e} {t : v.wire K}
    (hv : Staged g (Renovate.load v) t U (Renovate.limit m h))
    (hc : Small g h C) :
    Holds B (store v) g (t,Canvas.packed (Renovate.load v) C) U C h :=
  fun _ => ⟨hv,Canvas.opened ⟨rfl,le_rfl,le_rfl⟩ (hc.mono (Renovate.raised ..))⟩

end Curtain
end Rank2.Forest
