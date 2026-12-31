import Rank2.Internal.Protect

/-! Testing the zero point after an aligned coordinate update.
A failed test is a valid obstruction on the same three slots. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree)
open Surface

variable {m : ℕ} {s : Support m} {T : Tree s} {K : Type} [Field K]
    {a : Left m K} {B S W : Mid m K} {b : Right m K} {r i j : Fin m} {z t : K}
    {M N : Surface m K} {u v : Fin m → K}

def Pass (L : Surface 3 K) : Prop :=
  L.out = 0 ∧ direct L.lhs L.rhs 2 = 0 ∧ mixed L.lhs L.mid L.rhs 1 2 = 0

def EdgePass (M : Surface m K) (p : Fin m → Fin m) (r : Fin m) (z : K) (i : Fin m) : Prop :=
  Pass ((M.chart r (p i) i).update 0 z)

theorem pass_iff (h : Resolves B (scales (spike r z)) W) (p : Fin m → Fin m)
    (i : Fin m) (a : Left m K) (b : Right m K) (t : K) :
    EdgePass (shape t a B b) p r z i ↔
      t + (a*W*b) () () = 0 ∧ direct (moveL B W a) (moveR B W b) i = 0 ∧
      mixed (moveL B W a) (advance B W) (moveR B W b) (p i) i = 0 := by
  rw [EdgePass,chart_update,update_eq h]; rfl

theorem Duel.pass (h : Duel T a B b u v S) (hr : s r = true)
    (hw : Resolves (advance B S) (scales (spike r (t-u r))) W)
    (hs : Safe T (advance (advance B S) W) (moveR (advance B S) W (moveR B S b)))
    (hu : Witness a B b (Function.update v r t))
    (he : ∀ i, EdgePass (point a B S b) T.parent r (t-u r) i) :
    Duel T a B b (Function.update u r t) (Function.update v r t)
      (S + (W + S*B*W + W*B*S + S*B*W*B*S)) := by
  apply h.after hr hw hs hu
  · have hz := ((pass_iff hw T.parent T.root (moveL B S a) (moveR B S b)
      ((a*S*b) () ())).mp (he T.root)).1
    rw [h.lower.out,Matrix.zero_apply,zero_add] at hz
    ext i j; cases i; cases j; exact hz
  · constructor
    · intro i _
      exact ((pass_iff hw T.parent i _ _ _).mp (he i)).2.1
    · intro i _ _
      exact ((pass_iff hw T.parent i _ _ _).mp (he i)).2.2

theorem Duel.fails (h : Duel T a B b u v S) (hr : s r = true) (hi : s i = true)
    (hw : Resolves (advance B S) (scales (spike r (t-u r))) W)
    (he : ¬ EdgePass (point a B S b) T.parent r (t-u r) i) :
    ¬ Vanishes (T.predicted (advance B S) (moveR B S b))
      (advance B S) (moveR B S b) (trio r (T.parent i) i) 0 := by
  intro hv
  have hh := given_vanishes h.lower.safe h.lower.fits (trio_le hr (T.stays i hi) hi) hv
  have hu := spike_supported (trio_one r (T.parent i) i) (t-u r)
  have hd := hh.shift le_rfl hu hw 0
  apply he
  rw [point,pass_iff hw,h.lower.out,hh.atPoint _ hu hw,Matrix.zero_apply,zero_add]
  exact ⟨rfl,(hd.single (trio_three ..)).first,hd.mixed (trio_two ..) (trio_three ..)⟩

end Rank2.Internal.Bridge
