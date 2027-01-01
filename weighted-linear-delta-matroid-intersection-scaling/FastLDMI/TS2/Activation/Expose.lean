import FastLDMI.TS2.Activation.Revise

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

def expose (y : Store V K) (q : V → ℤ) (B : Matrix V V K) : Store V K :=
  ⟨⟨y.m,q,B⟩,y.nodes⟩

structure Refresh (P : Input V K) (A : Matrix V V K) (o q : V → ℤ) : Prop where
  alt : Alt A
  matrix : ∀ i j, P.mate i ≠ i → P.mate j ≠ j → A i j = P.mat i j
  price : ∀ i, P.mate i ≠ i → q i = o i

namespace Refresh
variable (w : Refresh P A o q)
include w

theorem real (v : Arbor.Real P C h o L t) :
    Arbor.Real (replace P A) C h q L t := by
  cases v with
  | point e => exact .point ⟨e.singleton,e.fixed,e.read⟩
  | pair e =>
    have a (i : V) (p : C i) : P.mate i ≠ i := by
      rcases (e.two i).mp p with rfl|rfl
      · exact e.ne.symm
      rw [e.returnTo]
      exact e.ne
    have b : AgreesOn P A C := fun i j z t => w.matrix i j (a i z) (a j t)
    exact (b.real (Arbor.Real.pair e)).congr rfl ⟨fun i z => w.price i (a i z),
      fun _ _ _ _ => rfl⟩
  | fork e g =>
    have b : AgreesOn P A C :=
      fun i j z t => w.matrix i j (e.ordinary i z) (e.ordinary j t)
    exact (b.real (Arbor.Real.fork e g)).congr rfl ⟨fun i z => w.price i (e.ordinary i z),
      fun _ _ _ _ => rfl⟩

theorem fair (h : o = y.q) (v : Arbor.Forest P All y L)
    (s : Respects (-q) q (exterior y.m L A)) :
    Arbor.Forest (replace P A) All (expose y q (exterior y.m L A)) L := by
  subst o
  have r := fun i a => w.real (v.stored i a)
  refine ⟨⟨v.fixed,fun i a => (r i a).face w.alt,v.block,
    fun i j _ _ h => s h,?_⟩,r⟩
  intro U _ _ e g
  exact sub_exterior (C:=All) (fun {_ _} _ => Iff.rfl) (v.toSurface.unit (Span.all _)) g

end Refresh

end Activation

end
end FastLDMI.TS2
