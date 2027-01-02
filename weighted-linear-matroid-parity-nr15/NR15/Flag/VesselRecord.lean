import NR15.Flag.VesselWitness
import NR15.Flag.VesselPost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F}
    {y z : ℝ}

variable {a : Fold.Panel F} {z₀ : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y₀ : Fin N → Fin N → F} {b : ℕ} {G L₀ : Grid F}
    {st : Status F} {w₀ : Cassette.Record F}
    {B : TagTree.Array} {H : Mem Card}
    {Δ : ℤ} {j₀ : ℕ} {r₁ : Bundle.Packet}
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
variable {U : Type} {job : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {A : Matrix (Fin N) (Fin N) F} {V : Publication F N (Fin m)}
    {Z : TagTree.Array} {W : Fold.Slot x → ℕ}
    (r₀ : Profile a x job f)
    (stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q)
    (focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val)
    (g : Ridge.Beat p q q₀ d n)
open Ordered.Pale

variable {D : Station.Stroke F N} {W₀ W₁ : Chamber.Cell F N m}
    {Ψ : ℕ → Dual F (Fin N → F)} {page : Page F}
open Ridge NR53.Skew.Hubs NR53.Wedge


/-- The chronological program data are part of the certificate.  The order
of equal-depth pairs may have come from an earlier placement of the axes. -/
def PaleRecord (r : Profile a x job f) (q₀ : Fold.Slot x) (A : Matrix (Fin N) (Fin N) F)
    (pay : Fin m → ℤ) (s : Fin N → ℤ) (V : Publication F N (Fin m))
    (W₀ W₁ : Chamber.Cell F N m) (u : Hearth.Bid F) :=
  let t := Slip.draft (Brine.job u.1.1.1)
  ∃ (I : Ids) (src : ℕ → Fin m), Layout r.sound q₀ I ∧
    u.1.1.1.1.1 = (Slip.clear a,q₀.val,I) ∧
    u.1.1.2.1 = Torch.paper a q₀ I true ∧
    u.1.1.2.2 = W₀.shift ∧ W₁.shift = W₀.shift + Torch.swing (Torch.paper a q₀ I true) ∧
    Nonempty (Batch.Shape W₀.data W₁.data t src) ∧
    Roll a x A job f pay s V (Fold.hub r.sound q₀)
      (Fold.bot q₀) W₀.data (Fold.top q₀) W₁.data ∧
    Filled a r.sound q₀ I t src ∧
    W₀.packet = (Batch.handle t).1 ∧ W₁.packet = (Batch.run t).1.1 ∧
    W₀.limit = Batch.base t ∧ W₁.limit = Batch.base t + Batch.width t ∧
    ∃ bill : Batch.Shape W₀.data W₁.data t src,
      W₁ = Flood.roof r.sound q₀ W₀.physical W₀.value bill W₁.shift

theorem exact_issue {D : Hearth.Demand F} {out : Copper.Reply F} {result : Hearth.Seal F}
    (spent : Cassette.issued C δ D (result,out) y) :
    result.1 = Hearth.close D.1.1 (out,Copper.entry (Hearth.order D.1.1,out)) := by
  obtain ⟨⟨u,_,_,⟨v,_,t,_,rfl⟩,_,_,_,_,rfl⟩,w,_,p,_,a⟩ := spent
  obtain ⟨_,_,f⟩ := Copper.total C
  have k := (f t).1.symm.trans (f p).1
  have h : v.1 = out := (congrArg Prod.fst k).trans a
  have e : v.2 = Copper.entry (Hearth.order D.1.1,v.1) := t.2.2.2
  rw [← h,← e]
  rfl

end NR15.Flag.Aux.Vessel

