import NR15.Flag.AuxAlign

/-! To compare two unreduced ledgers, feed a dual row to
the same numerical script. Removing the pivot commutes with an
injective renaming on the relevant region. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



theorem send_erase (φ : Dual F (Fin M → F)) {Z : Set (Fin N)}
    (i : Fin N) (y : Fin N → F) (u : Set.InjOn σ Z)
    (l : y ∈ zone F Z) (m : i ∈ Z) :
    Direct.erase (σ i) φ (send F σ y) = Direct.erase i (φ.comp (send F σ)) y := by
  apply localized (A := (Direct.erase (σ i) φ).comp (send F σ)) l
  intro j r
  rw [LinearMap.comp_apply,send_axis,Direct.reads,Direct.reads,LinearMap.comp_apply,
    send_axis]
  simp only [show σ j = σ i ↔ j = i from ⟨u r m,congrArg σ⟩]

variable {j : Cells d → ℕ} {j' : Cells d' → ℕ}
    (op : Congruent d d' e σ)
    (l : Paired z k z' k' σ)
    (sides : ∀ i, coords d i ∈ zone F (grove R k))
    (inj : Set.InjOn σ (grove R k))
    (id : ∀ i, j' (e i) = j i)
    (ok : Function.Injective j)

include op l sides inj id ok

theorem common_input (φ : Dual F (Fin M → F)) :
    ∃ X, readsAt d j false (φ.comp (send F σ)) X ∧ readsAt d' j' false φ X := by
  let row := Direct.erase (R.hub k) (φ.comp (send F σ)) ∘ coords d
  let X := Function.extend j row (fun _ => 0)
  have v (i : Cells d) : X (j i) = row i := ok.extend_apply _ _ i
  refine ⟨X,fun i _ => v i,?_⟩
  intro i _
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [id,v,op.places,l.pin,send_erase _ _ _ inj (sides i) (R.own _)]
  rfl

end NR15.Flag.Aux
