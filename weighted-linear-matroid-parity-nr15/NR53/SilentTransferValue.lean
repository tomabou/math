import NR53.SilentNameSpan
import NR53.CygnetFixed
import NR53.ReserveRename
import NR53.AlarmSweepCost

/-! Evaluate both shifted terms on demand, without an array of precomputed shifts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}

abbrev ShiftSource (F : Type) := Reserve.Config F × TransferPrice × Mem (Pile F) × ℕ

def shiftsOf (d : ShiftSource F) : Reserve.Shifts F :=
  transferCell d.1 d.2.1 d.2.2.1 d.2.2.2

def transferAt (a : Pane F) (d : ShiftSource F) (i t j : ℕ) :=
  let z := (a.2.1 (j-1)).2
  let s := shiftsOf d
  decide (stamp a j = t) &&
    !(decide (liftedAt s (j-1) i - z.2 * liftedAt s z.1 i = 0))

variable {d₁ : X → ShiftSource F}
theorem fixed_contribution (d : Fixed F d₁) (i : Fixed F i₁) (j : Fixed F j₁) :
    Fixed F (fun x => liftedAt (shiftsOf (d₁ x)) (j₁ x) (i₁ x)) := by
  have y := fixed_transferCell d.fst d.snd.fst d.snd.snd.fst d.snd.snd.snd j
  exact (fixed_axisAt j i).add (y.snd.mul (fixed_axisAt y.fst i))

theorem fixed_transfer (a : Fixed F p₁) (d : Fixed F d₁) (i : Fixed F i₁)
    (t : Fixed F t₁) (j : Fixed F j₁) :
    Fixed F (fun x => transferAt (p₁ x) (d₁ x) (i₁ x) (t₁ x) (j₁ x)) := by
  have z := j.dec (.num 1)
  have p := (a.snd.fst.get z).snd
  have r := (fixed_contribution d i z).sub (p.snd.mul (fixed_contribution d i p.fst))
  exact ((fixed_stamp a j).eq t).both r.isZero.neg

end NR53.Reserve.Splice
