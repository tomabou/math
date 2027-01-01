import FastLDMI.Gate.Route.Activities

/-! # Raw equipment may be widened without altering the shared settings -/

namespace FastLDMI.Gate.Route
open CallTree Global Numeric Numeric.Entry Envelope Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [DecidableEq K] {n x y m i : ℕ}
    {h : 0 < m}

variable {q p : Bank m (labels n x y) K} {J : IntegerInput n x y K} {s : LDMI.Result n x y}

theorem raw (h : 0 < m) (p q : Bank m (labels n x y) K)
    (H : ∀ b r a w t, Global.execute q b r a w t → Global.execute (edit q p) b r a w t)
    (g : Forest (Raw.package n x y h q))
    (e : Whole.outer (Raw.package n x y h q) J s (CallTree.forget g)) :
    ∃ f : Forest (Raw.package n x y h (edit q p)),
      Whole.outer (Raw.package n x y h (edit q p)) J s (CallTree.forget f) ∧
      total f = total g ∧ Console.activities (k:=edit q p) (h:=h) (n:=n) (x:=x) (y:=y) f =
        Console.activities (k:=q) (h:=h) (n:=n) (x:=x) (y:=y) g := by
  have u : Widen (Raw.machine q) (Raw.machine (edit q p)).op :=
    ⟨fun {x a w t} => H x.tree x.raw a w t⟩
  exact ⟨forest (v:=Raw.package n x y h q) u g,outer (v:=Raw.package n x y h q) u e,
    time (v:=Raw.package n x y h q) u g,activities u g⟩

variable {P Q : Program}

theorem installed (h : 0 < m) (p q : Bank m (labels n x y) K)
    (same : edit q p = p)
    (H : ∀ b r a w t, Global.execute q b r a w t → Global.execute p b r a w t)
    (g : Forest (Raw.package n x y h q))
    (e : Whole.outer (Raw.package n x y h q) J s (CallTree.forget g)) :
    ∃ f : Forest (Raw.package n x y h p),
      Whole.outer (Raw.package n x y h p) J s (CallTree.forget f) ∧
      total f = total g ∧ Console.activities (k:=p) (h:=h) (n:=n) (x:=x) (y:=y) f =
        Console.activities (k:=q) (h:=h) (n:=n) (x:=x) (y:=y) g := by
  have result := raw h p q (by rw [same]; exact H) g e
  rw [same] at result
  exact result

theorem controllers {N u : ℕ} {data : Global.Label m i}
    (d : Q.degree = P.degree) (a : Q.matrices = P.matrices)
    (g : Geometry m i N u data) (s : Numeric.Dynamic.Margin.Settings)
    (e f : Equipment m i K) :
    edit (Q.controller g s e) (P.controller g s f) = P.controller g s f := by
  simp only [Program.controller,d,a]
  rfl

theorem shared (d : Q.degree = P.degree) (a : Q.matrices = P.matrices) :
    edit (Q.selected K n x y) (P.selected K n x y) = P.selected K n x y := by
  rcases P with ⟨j,p,r,u⟩
  rcases Q with ⟨l,q,t,v⟩
  change l = j at d
  change t = r at a
  subst l t
  unfold Program.selected
  dsimp only
  apply controllers <;> rfl

set_option maxHeartbeats 680000 in
theorem selected (d : Q.degree = P.degree) (a : Q.matrices = P.matrices)
    (H : ∀ B r a w k, Global.execute (Q.selected K n x y) B r a w k →
      Global.execute (P.selected K n x y) B r a w k)
    (g : Forest (Q.pages K n x y))
    (e : Whole.outer (Q.pages K n x y) J s (CallTree.forget g)) :
    ∃ f : Forest (P.pages K n x y),
      Whole.outer (P.pages K n x y) J s (CallTree.forget f) ∧
      total f = total g ∧ Console.route P f = Console.route Q g := by
  exact installed (J:=J) (s:=s) (Console.height Q n x y)
    (P.selected K n x y) (Q.selected K n x y) (shared d a) H g e

theorem present (Q : Program) (g : Forest (Q.pages K n x y)) :
    ∀ B r a w, Console.Activity.command B r a w ∈ Console.route Q g →
      ∃ k, Global.execute (Q.selected K n x y) B r a w k := by
  intro B r a w e
  exact runs (n:=n) (x:=x) (y:=y) (h:=Console.height Q n x y) (q:=Q.selected K n x y)
    g (.command B r a w) e

end

end FastLDMI.Gate.Route
