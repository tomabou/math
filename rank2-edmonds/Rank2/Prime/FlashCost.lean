import Rank2.Prime.FlashPack

/-! Executing the protected one-site displacement on the full table. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Numeric.Flash
open Frag
variable {K : Type} [Field K] [DecidableEq K] {d m w h : ℕ} {g : Gauge K}
    {z : Fin d → K} {W : Cells m K} {k i j : Fin m} {a b t : K}

def unitW := 128+cap out
def unitH (h : ℕ) := max (Atomic.roof 128 h) (Atomic.roof (cap out) (Atomic.roof 128 h))
def table (m : ℕ) : Code (Focus m) (Star.TableW m) :=
  .tab fun i => .tab fun j => .seq (pick i j) out
def tableW (m : ℕ) := m*(m*(unitW+2)+2)

theorem run_one (hl : Low g h (Focus m) (W,k,t,b)) (i j : Fin m) :
    Cost g (.seq (pick i j) out) (W,k,t,b) (shift W k t i j) unitW (unitH h) := by
  have he := (pick_ok b hl i j).fixed out
  rw [val_out] at he
  exact he

theorem table_ok (hl : Low g h (Focus m) (W,k,t,b)) :
    Cost g (table m) (W,k,t,b) (shift W k t) (tableW m) (unitH h) := by
  have he := Cost.table (I := Fin m) (B := Table (Fin m) Star.Box)
    (v := shift W k t) (p := fun i => .tab fun j => .seq (pick i j) out)
    (fun i => Cost.table (v := shift W k t i) (p := fun j => .seq (pick i j) out)
      (fun j => run_one hl i j))
  rw [Fintype.card_fin] at he
  exact he

abbrev Reply (m : ℕ) := Both Scalar (Star.TableW m)
abbrev Action (d m : ℕ) := Code (Entry d m) (Reply m)
def applyShift (d m : ℕ) : Code (Both (Entry d m) Scalar) (Reply m) :=
  let X : Code (Both (Entry d m) Scalar) (Focus m) := .seq .fst .snd
  .pair .snd (.seq (.pair (.seq X .fst) (.pair (.seq (.seq X .snd) .fst) (.pair .snd .snd))) (table m))

def run (q : Choice d m) : Action d m := .keep (choose q) (applyShift d m)
def time (m w : ℕ) := chooseW m w + tableW m
def peak (m h : ℕ) (P : Polynomial ℕ) := max (chooseH m h P) (max h (unitH h))

theorem applied (hl : Low g h (Focus m) (W,k,a,b)) (ht : height g t ≤ h) (z : Fin d → K) :
    Cost g (applyShift d m) ((z,W,k,a,b),t) (t,shift W k t) (tableW m) (max h (unitH h)) := by
  have hy := Cost.snd (A := Entry d m) (B := Scalar) (g := g) (h := h)
    (y := t) (z,W,k,a,b) ht
  have hp := (Peek.fst (A := Entry d m) (B := Scalar) g (z,W,k,a,b) t).right.cost hl
  have hv := hp.left.pair (hp.right.left.pair (hy.pair hy))
  have he := hy.pair (hv.seq (table_ok (g := g) (h := h) (W := W) (k := k) (t := t) (b := t)
    ⟨hl.1,trivial,ht,ht⟩))
  exact he.weaken (by simp) (by simp)

variable {q : Choice d m} {P : Polynomial ℕ}

theorem run_ok (hl : Low g h (Focus m) (W,k,a,b)) (ha : Stage.Alphabet g h z)
    (hq : Fast.Avoids q w P) (hd : 3 ≤ d) (hw : Standard W) (hn : ¬(a = 0 ∧ b = 0)) :
    ∃ t, Good W k t ∧ Detect t a b ∧
      Cost g (run q) (z,W,k,a,b) (t,shift W k t) (time m w) (peak m h P) := by
  obtain ⟨t,hh,ht,he⟩ := choose_ok hl ha hq
  exact ⟨t,hh.good hw,hh.detect hd ha.1 hn,he.keep (applied hl ht z)⟩

end Numeric.Flash

end Rank2.Prime
