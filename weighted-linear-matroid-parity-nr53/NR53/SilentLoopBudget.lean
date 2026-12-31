import NR53.SilentLoopMarch
import NR53.WhileCost
import NR53.ReservePaceBound

/-! Compile any such execution with a supplied bound on loop iterations. The program sees only the stripped input, settings, numerical plate, compact state and upper bound. -/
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

section

namespace Visit

end Visit

end

/-! Compute a coarse loop limit from dimensions, input list lengths and the number of initial alarms. The actual running time uses the traversed prefix. -/
abbrev LineInput (F : Type) := (((Data F × Settings F) × Plate F × ℕ) × LineUp F) × ℕ
def lineInput (a : Data F) (h : Settings F) (v : Plate F) (ℓ : ℕ) (f : LineUp F) (d : ℕ) :
    LineInput F :=
  ((((dropGrid a,h),v,ℓ),f),d)
def limitAt (a : Data F) (h : Settings F) (f : LineUp F) (d : ℕ) :=
  counter (rulesOf h) d (frontOf a f)

theorem fixed_limit {b : X → Data F} {m : X → Settings F} {v : X → LineUp F}
    {i₀ : X → ℕ} (p : Fixed F m) (w : Fixed F v) (d : Fixed F i₀) :
    Fixed F (fun i => limitAt (b i) (m i) (v i) (i₀ i)) := by
  have n := p.fst.snd.snd.snd.fst
  have k := p.fst.snd.snd.snd.snd
  have t := k.inc (.num 1)
  have f := ((w.snd.fst.fst.fst.inc ((Fixed.num 2).times n)).times t).inc
    (fixed_ceiling n k d)
  have y := w.snd.snd
  have h := (y.fst.fst.fst.times t).inc
    ((y.snd.fst.fst.fst.inc y.snd.snd.fst.fst).times t)
  exact (((Fixed.num 2).times f).inc h).inc
    ((Fixed.num 2).times ((((Fixed.num 3).times n).times n).times t))

end NR53.Reserve.Splice
