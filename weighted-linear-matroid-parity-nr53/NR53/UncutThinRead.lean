import NR53.UncutThinExact
import NR53.UncutThinSend
import NR53.UncutAlarmStep
import NR53.PulseSet

/-! Reading a scene from physical storage and axis metadata. The scan of sources and the reads of stack tops are charged separately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut
open Front Front.Look
variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ}
  {I : Type*} {T : I → ℝ} {z : Cabinet F} {a : MapData F} {u : Data F}
  {x : I → Cabinet F} {b : I → MapData F} {d : I → ℕ} {r : I → Packet F}
  {w : I → Mid F} {v : Held.Frame F} {s : Pocket F}

open Timeline Alarm

theorem read_dock {y : I → Held.Frame F} (h : Budget T)
    (l : ∀ i, ((x i).1.1.1.1.1.1:ℝ) ≤ T i) :
    Paid F (fun i => (thin (x i),y i)) (fun i => dock (x i).1.1 (y i)) T := by
  let j := fun i => (thin (x i),y i)
  have u := Fixed.var (F:=F) (X:=Cabinet F × Held.Frame F)
  have w := Fixed.var (F:=F) (X:=(Cabinet F × Held.Frame F) × ℕ)
  have y := u.fst.fst.fst.fst
  have k := y.fst.fst.fst.payTab (.lit 0) (Pulse.fixed_light w.fst.fst.fst.fst w.snd) j h l
  exact (((u.snd.pair Scope.fixed_neutral).pair (y.fst.fst.pair (y.snd.pair y.fst.snd.fst))).paid j h).pair k

theorem read_heads {m : I → ℕ} (h : Budget T) (l : ∀ i, (m i:ℝ) ≤ T i) :
    Paid F (fun i => (m i,thin (x i))) (fun i => Track.heads (m i) (x i)) T := by
  have u := Fixed.var (F:=F) (X:=ℕ × Cabinet F)
  have w := Fixed.var (F:=F) (X:=(ℕ × Cabinet F) × ℕ)
  have g := w.fst.snd.snd.get w.snd
  exact u.fst.payTab ((Fixed.num 0).pair (.lit 0)) (g.fst.pair (top_cost g).snd.snd.fst)
    (fun i => (m i,thin (x i))) h l

theorem read_names (h : Budget T) (l : ∀ i, (((x i).1.1.1.1.1.1+1:ℕ):ℝ) ≤ T i) :
    Paid F (fun i => thin (x i)) (fun i => owners (x i)) T := by
  have u := Fixed.var (F:=F) (X:=Cabinet F)
  exact paid_names u.fst.fst.fst.fst.fst.fst u.fst.fst.fst.fst.snd.fst
    (fun i => thin (x i)) h l
end NR53.Phys.Uncut
