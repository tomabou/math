import FastLDMI.TS2.Recursive.Supply

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Activation

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

def replace (P : Input V K) (A : Matrix V V K) := {P with mat := A}

def AgreesOn (P : Input V K) (A : Matrix V V K) (C : V → Prop) :=
  ∀ i j, C i → C j → A i j = P.mat i j

namespace AgreesOn
variable (w : AgreesOn P A C)
include w

theorem restrict (s : ∀ i, D i → C i) : AgreesOn P A D :=
  fun i j a b => w i j (s _ a) (s _ b)

theorem matrix (g : Span C e) : A.submatrix e e = P.mat.submatrix e e :=
  Matrix.ext fun i j => w _ _ (g.mem i) (g.mem j)

theorem tile (g : Span C e) (q : V → ℤ) (L : Matrix V V K) :
    (replace P A).tile e q L = P.tile e q L := by
  simp only [Input.tile,replace,w.matrix g]
  rfl

theorem face (u : Arbor.Face P C h q L) : Arbor.Face (replace P A) C h q L := by
  refine ⟨u.center,u.mate,u.isolated,u.parity,u.point,u.unit,?_⟩
  intro U _ _ e s
  rw [w.tile s]
  exact u.good s

theorem surface (u : Surface P C x L) : Surface (replace P A) C x L := by
  refine ⟨u.fixed,fun i a => ?_,u.block,u.price,?_⟩
  · exact (w.restrict (fun j (p : region C x.m (x.m i) j) => p.1)).face (u.faces i a)
  intro U _ _ e s
  rw [u.contact s]
  exact (congrArg (exterior (x.m ∘ e) (L.submatrix e e)) (w.matrix s)).symm

theorem pair (u : Pair P C h q L R J) : Pair (replace P A) C h q L R J := by
  refine ⟨u.two,u.ne,u.returnTo,u.parity,u.amount,u.read,u.unit,?_,u.price⟩
  intro U _ _ e s
  rw [u.contact s]
  simp only [replace,w.matrix s]

theorem branch (u : Branch P C h q L l φ x M) :
    Branch (replace P A) C h q L l φ x M := by
  refine ⟨w.surface u.low,u.positive,u.center,u.split,u.ordinary,u.parity,u.ready,
    u.prices,u.map,?_,?_⟩
  · intro U _ _ e s
    rw [w.tile s];exact u.base s
  intro U _ _ e s
  rw [w.tile s];exact u.top s

theorem real (u : Arbor.Real P C h q L t) :
    Arbor.Real (replace P A) C h q L t := by
  induction u with
  | point a => exact .point ⟨a.singleton,a.fixed,a.read⟩
  | pair a => exact .pair (w.pair a)
  | fork a _ ih => exact .fork (w.branch a) fun i p => ih i p (w.restrict fun _ z => z.1)

end AgreesOn

end Activation

end
end FastLDMI.TS2
