import NR53.BundleLapPath
import NR53.SilentLoopBudget

/-! A public guard for the number of iterations, computed without touching any of the omitted axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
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
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {Z : I → Pause F} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}

def maxTrips (a : Data F) (h : Splice.Settings F) (f : LineUp F) (d : ℕ) :=
  limitAt a h f d + 2*h.1.2.2.2.1*(h.1.2.2.2.2+1)

theorem trips_le (a : Data F) (h : Splice.Settings F) (f : LineUp F) (d : ℕ)
    (q : sideLen (contents b f.2.2.2) ≤ 2*h.1.2.2.2.1) :
    limitAt a h (virtual b f) d ≤ maxTrips a h f d := by
  have y := Nat.mul_le_mul_right (h.1.2.2.2.2+1) q
  unfold maxTrips limitAt counter
  dsimp only [virtual,presented,frontOf,tableOf,rulesOf,dispatchFor]
  omega

abbrev Parcel (F : Type) := LineInput F × Directory

def parcel (a : Data F) (b : Directory) (h : Splice.Settings F) (v : Plate F)
    (ℓ : ℕ) (f : LineUp F) (d : ℕ) : Parcel F := (lineInput a h v ℓ f d,b)

theorem fixed_trips {a : X → Data F} {m : X → Splice.Settings F} {f : X → LineUp F}
    {i₀ : X → ℕ} (p : Fixed F m) (w : Fixed F f) (d : Fixed F i₀) :
    Fixed F (fun i => maxTrips (a i) (m i) (f i) (i₀ i)) :=
  (Splice.fixed_limit (b:=a) p w d).inc
      (((Fixed.num 2).times p.fst.snd.snd.snd.fst).times (p.fst.snd.snd.snd.snd.inc (.num 1)))

end NR53.Reserve.Bundle
