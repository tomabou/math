import FastLDMI.Window.Recode.Normal

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Recode
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

variable {V U E K : Type} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E] [Field K]
  {C : V → Prop} {D : U → Prop} {e : U → V} {g : V → U} {j : E → U}
  {P : Input V K} {Q : Input U K} {L M R J : Matrix V V K} {h i : V}
  {f : V → K} {q : V → ℤ} {l : ℤ} {b : Bed V K} {x : Store V K}
  {a : V → Twig V K} {t : Twig V K} {n : ℕ}

def portion (e : U → V) (g : V → U) (P : Input V K) : Input U K :=
  ⟨g ∘ P.mate ∘ e,P.pay ∘ e,P.mat.submatrix e e⟩

structure Zone (C : V → Prop) (e : U → V) (g : V → U) : Prop
    extends Arbor.Span C e where
  back : ∀ i, C i → e (g i) = i

namespace Zone
variable (u : Zone C e g)
include u

theorem right (i : U) : g (e i) = i := u.inj (u.back _ (u.mem i))

theorem index (w : ∀ i, C i → C (P.mate i)) :
    Index C All P (portion e g P) e g :=
  ⟨fun i _ => u.mem i,fun _ _ => trivial,u.back,fun i _ => u.right i,w,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem reverse (w : ∀ i, C i → C (P.mate i)) :
    Index All C (portion e g P) P g e := by
  refine ⟨fun _ _ => trivial,fun i _ => u.mem i,fun i _ => u.right i,u.back,
    fun _ _ => trivial,?_,?_,?_⟩
  · intro i h
    change _ = e (g (P.mate (e (g i))))
    rw [u.back _ h,u.back _ (w _ h)]
  · intro i h
    change _ = P.pay (e (g i))
    rw [u.back _ h]
  intro i j h k
  change _ = P.mat (e (g i)) (e (g j))
  rw [u.back _ h,u.back _ k]

theorem pick (s : Forest P C x L) (sk : Alt P.mat) (m : Tier.Normal n .empty C x) :
    Forest (portion e g P) All (view e g x) (L.submatrix e e) ∧
    Tier.Normal n .empty All (view e g x) := by
  have i := u.index fun _ => s.mate
  exact ⟨i.forest s ⟨fun i => sk.diag (e i),fun i j => sk.skew (e i) (e j)⟩,i.normal s m⟩

theorem lower {y : Store U K} {M : Matrix U U K}
    (w : ∀ i, C i → C (P.mate i)) (sk : Alt P.mat)
    (s : Forest (portion e g P) All y M) (m : Tier.Normal n .empty All y) :
    Forest P C (view g e y) (M.submatrix g g) ∧
    Tier.Normal n .empty C (view g e y) :=
  ⟨(u.reverse w).forest s sk,(u.reverse w).normal s m⟩

end Zone

theorem small (s : Forest P All x L) (m : Tier.Normal n .empty All x)
    (w : PartOf x.m All C) :
    Forest P C x L ∧ Tier.Normal n .empty C x := by
  refine ⟨s.trim w,fun i k => ?_⟩
  rw [w.region_eq k]
  exact m _ trivial

end Recode

end
end FastLDMI.Gliding
