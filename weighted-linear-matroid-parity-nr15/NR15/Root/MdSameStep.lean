import NR15.Root.MdTrail
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Migrate
open NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

open NR53.Replace.Adaptive
local notation "same" => Function.Embedding.refl (Fin n)


theorem Aligned.step (h : Aligned n x y k t) (b : k < x.count) (d : t < y.count) :
    NR15.Reel.step n x.tape k = NR15.Reel.step n y.tape t := by
  have g : (orderTag n x.tape).col k = (orderTag n y.tape).col t := by
    funext i
    exact (rectangle_in x.tape.2.2 b i.isLt).trans ((h.col i).trans
      (rectangle_in y.tape.2.2 d i.isLt).symm)
  have p : Old.pin n x.tape k = Old.pin n y.tape t := by
    have e : (x.tape.2.1.2 k).1 = (y.tape.2.1.2 t).1 := h.pin
    rw [Old.pin,Old.pin,e]
  rw [NR15.Reel.step,NR15.Reel.step,Old.delta,Old.delta,g,p]

end NR15.Root.Migrate
