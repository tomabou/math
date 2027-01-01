import FastLDMI.Arms.TJ.Lane.Bundle

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Lane

variable {A I K : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I] [Field K]
    {a b : A} {i j k : I} {J : A → Board I K} {R : I → I → K}
    {ρ : I → K} {t w : Finset I}

variable {x y z : Idx A I} {S U : Finset (Idx A I)}
    {u : Col (Idx A I) K} {v : Col I K}

def sheet (J : A → Board I K) (R : I → I → K) : Board (Idx A I) K :=
  (split (fun _ => 1) 0,
   fun x => Sum.elim (fun _ => 0) (fun i => split (fun a => (J a).1 i) (R i)) (ofLex x))

def wide (A : Type) (ρ : I → K) : Idx A I → K := split 0 ρ

def columns (J : A → Board I K) (R : I → I → K) (ρ : I → K) :=
  view (symbols (sheet J R)) (wide A ρ)

def Fit (J : A → Board I K) (R : I → I → K) :=
  ∀ a, (J a).2 = R

theorem src_col : columns J R ρ (src a) = ⟨1,0,0⟩ := rfl
theorem pos_col : columns J R ρ (pos i) =
    ⟨0,ρ i,split (fun a => (J a).1 i) (R i)⟩ := rfl

@[simp] theorem src_eval : u.eval (columns J R ρ (src a)) = u.f := by
  simp [src_col,Col.eval]

theorem ordered (z : ∀ i j, i ≤ j → R i j = 0) :
    Dag.Ordered (columns J R ρ) := by
  intro x y
  induction x using Lane.cases with
  | u a => intro; rfl
  | v i =>
    induction y using Lane.cases with
    | u a =>
      intro k
      exact (k.not_gt src_first).elim
    | v j =>
      intro k
      exact z _ _ (Sum.Lex.inr_le_inr_iff.mp k)

theorem wide_zero : wide A (0 : I → K) = 0 := by
  ext x
  induction x using Lane.cases <;> rfl

end Lane

end
end FastLDMI.Arms.TJ
