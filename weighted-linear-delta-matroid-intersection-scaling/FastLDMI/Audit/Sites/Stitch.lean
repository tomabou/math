import FastLDMI.Audit.Sites.Setup
import FastLDMI.Arms.TF.Solve

/-!
Compute the width from cached child widths, then initialize the axis
and compile the result of the explicit setup loops. `TF.emitCost`
is sufficient for the width traversal. In each iteration the cached
width and the two additions are scalar operations.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF

def countWidth : List (Entry V K) → Measured ℕ
  | [] => ⟨0,steps [.read,.jump]⟩
  | x::l =>
    let a := countWidth l
    ⟨x.api.width+1+a.result,a.time+steps [.read,.jump,.read,.add,.add]⟩

omit [Field K] [DecidableEq V] in
theorem countWidth_exact (U : List (Entry V K)) :
    countWidth U = ⟨width U,emitCost U⟩ := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    rw [countWidth,ih,emitCost,width]
    simp [steps,Nat.add_comm]

def started (U : List (Entry V K)) :=
  let a := countWidth U
  Measured.mk a.result (a.time+steps [.read,.jump,.read,.jump,.write,.read,.read,.write,.write,.write]
    + (a.result+1)*steps [.read,.jump,.read,.add,.read,.write,.write,.jump])

omit [Field K] [DecidableEq V] in
theorem started_exact (U : List (Entry V K)) :
    started U = ⟨width U,startCost U⟩ := by unfold started; rw [countWidth_exact]; rfl

variable [DecidableEq K] {U : List (Entry V K)} {A : Site V K} {ol : AxesOrder}
    {E : Engine V K}

inductive StitchRows (ol : AxesOrder) (B : Matrix V V K) (A : Site V K)
    (U : List (Entry V K)) : Engine V K → ℕ → Prop
  | run {t p J b} :
      t = started U → p = setupRows t.result B A U →
      Compile (ol t.result) p.result.1 p.result.2 J b →
      StitchRows ol B A U (joined U (ol t.result) p.result.1 J) (t.time+p.time+b)

omit [DecidableEq V] in
theorem stitch_iff : Stitch ol B A U E m ↔ StitchRows ol B A U E m := by
  constructor
  · intro z
    cases z with
    | compile x => exact .run (started_exact _).symm (setup_exact _ _ _ _).symm x
  intro z
  cases z with
  | @run t p J b q y x =>
    rw [started_exact] at q
    rw [setup_exact] at y
    subst t p
    exact .compile x

end FastLDMI.Audit.Sites
