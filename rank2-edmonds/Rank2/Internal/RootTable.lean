import Rank2.Internal.RootCell

/-! Materializing the leaf table, weight vector, and mask, for a
dynamically selected centre. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.RootCell
open Frag Cut

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {R : Reader D m}
    {i j k : Fin m} {a : SiteAddr D m}

def equal (a : SiteAddr D m) (i : Fin m) :=
  Code.seq (.pair (.addr i) a) (Bridge.Scene.same m)

def cell (R : Reader D m) (a : SiteAddr D m) (i j : Fin m) : Code D Box :=
  .seq (.pair (.pair (equal a i) (equal a j))
    (.pair (.pair (.pair (R (.addr i) a) (R (.addr j) a))
      (.pair (R a (.addr j)) (R (.addr i) (.addr j))))
      ((R a a).get 0 1))) build

def weightF (R : Reader D m) (a : SiteAddr D m) : Code D (Point m) :=
  .tab fun i => (R (.addr i) a).get 1 0

def leafF (a : SiteAddr D m) : Code D (Mask m) := .tab fun i => opposite (equal a i)

def tableF (R : Reader D m) (a : SiteAddr D m) : Code D (TableW m) :=
  .tab (fun i => .tab (cell R a i))

def fee := 262 + cap build
def peak (b : ℕ) := max (max 12 b) (cap build*(max 12 b+1))

variable (ha : At g a X k)
include ha

theorem equal_ok (i : Fin m) :
    Tests g (equal a i) X (i = k) 44 12 :=
  Tests.equal (at_const g X i) ha

theorem leaf_ok : Cost g (leafF a) X (included (leaves k)) (m*48) 12 :=
  tab_mask (fun i => (equal_ok ha i).opposite)

variable (hr : Reads g R X W 34 b)
include hr

theorem weight_ok : Cost g (weightF R a) X (weight W k) (m*40) b := by
  have he := Cost.table (I := Fin m) (B := Scalar) (v := weight W k)
    (p := fun i => (R (.addr i) a).get 1 0) (fun i => (hr (at_const g X i) ha).cell 1 0)
  rw [Fintype.card_fin] at he; exact he

theorem cell_ok (i j : Fin m) :
    Cost g (cell R a i j) X (table W k i j) fee (peak b) := by
  have h₁ := (equal_ok ha i).flag _ decide_eq_true_iff
  have h₂ := (equal_ok ha j).flag _ decide_eq_true_iff
  have h₃ := (hr (at_const g X i) ha).pair (hr (at_const g X j) ha)
  have h₄ := (hr ha (at_const g X j)).pair (hr (at_const g X i) (at_const g X j))
  have h₅ := (hr ha ha).cell 0 1
  have ht := ((h₁.pair h₂).pair ((h₃.pair h₄).pair h₅)).weaken
    (show _ ≤ 262 by decide) (show _ ≤ max 12 b by omega)
  rw [← build_eq]
  exact ht.fixed build

theorem table_ok :
    Cost g (tableF R a) X (table W k) (collectW m fee) (peak b) := by
  have he := Cost.table (I := Fin m) (B := Table (Fin m) Box) (v := table W k)
    (p := fun i => .tab (cell R a i))
    (fun i => Cost.table (I := Fin m) (B := Box) (v := table W k i)
      (p := cell R a i) (cell_ok ha hr i))
  rw [Fintype.card_fin] at he; exact he

end Rank2.Internal.Star.RootCell
