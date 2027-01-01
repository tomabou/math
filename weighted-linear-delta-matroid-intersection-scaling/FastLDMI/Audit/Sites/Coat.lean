import FastLDMI.Audit.Sites.Descriptor
import FastLDMI.Arms.TJ.Coat.Finish

/-!
The closures installed in an engine capture the original rows. During
pin registration, the traversal tail and the *whole* list for building
an impulse must be different arguments. This distinction also prevents
accidentally rescanning the ambient set at each registration.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Coat Arms.TJ.Shield
noncomputable section

def coverRows (xs : List V) (D : Finset V) (f : (V → K) → ℕ → K → Measured K)
    (eval : (V → K) → Measured (List K)) (r : V → K) : Measured (List K) :=
  let x := clear D r xs
  let y := eval x.result
  let z := revise (f r) y.result 0
  ⟨z.result,x.time+y.time+z.time+steps [.read,.read,.jump,.read,.jump,.read,.read,.jump]⟩


def wrapRows (xs : List V) (D : Finset V) (f : (V → K) → ℕ → K → Measured K)
    (E : TF.Engine V K) : TF.Engine V K := ⟨E.width,coverRows xs D f E.eval,E.fetch⟩

theorem cover_exact {l : List V} (v : l = order d s) (D : Finset V)
    (f : (V → K) → ℕ → K → Measured K) (eval : (V → K) → Measured (List K)) :
    coverRows l D f eval = cover d s D f eval := by subst l; rfl

theorem wrap_exact {l : List V} (v : l = order d s) (D : Finset V)
    (f : (V → K) → ℕ → K → Measured K) (E : TF.Engine V K) :
    wrapRows l D f E = wrap d s D f E := by subst l; rfl

variable [DecidableEq K] {A : Site V K} {xs : List V}
def impulseRows (xs : List V) (E : TF.Engine V K) (i : V) : Measured ℕ :=
  let r := unit K i xs
  let t := E.eval r.result
  let z := Route.first t.result
  ⟨z.result,r.time+t.time+z.time+steps [.read,.read,.jump,.read,.jump,.read,.jump,.write]⟩


def assignRows (xs : List V) (D : Finset V) (m : V → V) (A : Site V K) (E : TF.Engine V K)
    (z : Pins V) : List V → Measured (Pins V)
  | [] => ⟨z,steps [.read,.jump,.read]⟩
  | i::l =>
    let y := assignRows xs D m A E z l
    if i ∈ A.zone ∧ i ∈ D ∧ m i ∉ A.zone ∧ A.normal i = 0 then
      let k := impulseRows xs E i
      ⟨register y.result i k.result,y.time+k.time+steps [
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,
      .jump,.read,.read,.jump,.read,.jump,.read,.jump,.write,.write,
      .write,.read,.jump,.read]⟩
    else ⟨y.result,y.time+steps [
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,
      .jump,.read,.read,.jump,.read,.jump]⟩


def pinsRows (xs : List V) (D : Finset V) (m : V → V) (A : Site V K) (E : TF.Engine V K) :=
  let t := xs
  let b := blankTable E.width t
  let y := assignRows xs D m A E b.result t
  (⟨y.result,b.time+y.time+steps [.read,.read,.jump,.read,.jump]⟩ : Measured (Pins V))


theorem impulse_exact (v : xs = order d s) (E : TF.Engine V K) (i : V) :
    impulseRows xs E i = impulse d s E i := by subst xs; rfl

theorem assign_exact (v : xs = order d A.zone) (D : Finset V) (u : V → V)
    (E : TF.Engine V K) (z : Pins V) (l : List V) :
    assignRows xs D u A E z l = assign d D u A E z l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [assignRows,assign,ih,impulse_exact v]

theorem pins_exact (v : xs = order d A.zone) (D : Finset V) (u : V → V)
    (E : TF.Engine V K) : pinsRows xs D u A E = pins d D u A E := by
  dsimp only [pinsRows,pins]
  rw [assign_exact v, v]

end

end FastLDMI.Audit.Sites
