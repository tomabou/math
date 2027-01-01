import FastLDMI.Tier.Maximum.Charges

/-! # Certification of simultaneous root exchanges -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



open Traverse Service Stream Scaling

variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {L : Polar.Change (Axes T I) K}
    {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}
    {q : DTree.Processor K} {exec : Inquiry (Axes T I) K}
    {φ : Axes T I → ℕ} {reg : DTree.Registry (name u₀.m)}
    {sel : Finset (Axes T I)}

set_option synthInstance.maxSize 1000

theorem size_terms (I : Type) [Fintype I] (t : Finset T) :
    Fintype.card t ≤ Fintype.card (Axes T I) :=
  Fintype.card_le_of_injective _ (at_injective I t)

variable [DecidableEq K]

set_option maxHeartbeats 400000 in
theorem project (real : MM.Realizes g₀ ε S T' C D)
    (sc : DTree.Online.Scale C D ε (6*(Fintype.card (Axes T I)+1)) M R)
    (s : Seat A c U p w P u₀.toBed L) (r : Reg s.layout.table (axes t sel))
    (a : z.stage k = beginFrom u₀ Y) (b : k ≤ Fintype.card (Axes T I))
    (j : Index t) (v : Index (Axes T I)) (h : Axes T I)
    (head : Port.hub reg.head = u₀.m) (dirs : Assigned z k id reg)
    (resp : Responds z σ le_rfl R M exec) :
    let B := tight u₀.q u₀.B
    let y := capture j reg v g₀ h (atTerminal I t) sel B (subcalls exec id reg)
    let n := Fintype.card (Axes T I)
    Answered z σ u₀ t y.value ∧
      (y.cost:ℝ) ≤ R*((2*basic M n+allowance M n n
        (portion volume J k id) (portion area J k id):ℕ):ℝ) := by
  have q := tight_alt (show Alt u₀.B from s.sheet.alt (Span.all _)) u₀.q
  let post := requires z σ le_rfl id reg.head False
  let bill := DTree.price R M J k id (name u₀.m)
  obtain ⟨replies,g,t₀,e,y⟩ := capture_ok (post:=post) (price:=bill)
    (ask:=subcalls exec id reg) real sc j reg v h (atTerminal I t)
      sel q (selected s head r) (size_terms _ _)
      (fun i z m => calls_paid dirs resp False i z m (fun h => h.elim))
  exact ⟨e.symm ▸ answer s a dirs g t₀,cost_capture replies h sc.large b M y⟩

end
end FastLDMI.Tier.Maximum
