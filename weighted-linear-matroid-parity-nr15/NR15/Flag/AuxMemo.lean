import NR15.Flag.AuxSame
import NR15.Flag.BundleRequest

/-! An issued request can be reused as a logical witness. It need
not be kept in the mutable memory after its solver reply. -/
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



structure Replay (d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L) (d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L')
    (e : Cells d ≃ Cells d') (σ : Fin N → Fin M) : Prop extends Congruent d d' e σ where
  tone : ∀ i, tones d' (e i) = tones d i
  rates : ∀ i, wages d' (e i) = wages d i
  ranks : ∀ i, order d' (e i) = order d i

namespace Replay
variable (r : Replay d d' e σ) (l : Paired z k z' k' σ)
    (sides : ∀ i, coords d i ∈ zone F (grove R k))
    (w : Work d) (v : Work d')
    {u : ↥(NR15.Flag.Ordered.TF.Children z k)}
    {u' : ↥(NR15.Flag.Ordered.TF.Children z' k')}
    {j : Cells d → ℕ} {j' : Cells d' → ℕ}
    (ren : ∀ i, j' (e i) = j i)
    {M₀ : NR15.Root.TF.Request F}
    (a₀ : Represents d u j M₀)

include ren in
theorem names : univ.image j' = univ.image j := by
  rw [← NR15.Root.Flag.M1.image_every e,image_image,show j' ∘ e = j from funext ren]

include r l sides w v ren a₀ in
theorem represents (pivot : e (hubCell d u) = hubCell d' u') :
    Represents d' u' j' M₀ := by
  have av := a₀.stored
  have z₀ := r.initial l sides
  have b₀ := r.matrix l sides w v
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rintro i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [ren,ren]
    exact fun t => congrArg e (av.inj t)
  · rw [show DNS.names j' = DNS.names j from names ren]
    exact av.all
  · intro i; obtain ⟨i,rfl⟩ := e.surjective i
    rw [ren,av.color,charcoal,charcoal,r.tone]
  · intro i j; obtain ⟨i,rfl⟩ := e.surjective i; obtain ⟨j,rfl⟩ := e.surjective j
    rw [ren,ren,av.input,← b₀]; rfl
  · intro i; obtain ⟨i,rfl⟩ := e.surjective i
    rw [ren,av.index,← r.post i,ren]
  · intro i; obtain ⟨i,rfl⟩ := e.surjective i
    rw [ren,a₀.probe,← z₀]; rfl
  · intro i; obtain ⟨i,rfl⟩ := e.surjective i
    rw [ren,a₀.rank,r.ranks]
  · intro i; obtain ⟨i,rfl⟩ := e.surjective i
    rw [ren,a₀.amount,r.rates]
  · intro i; obtain ⟨i,rfl⟩ := e.surjective i
    rw [ren];exact a₀.less _
  rw [← pivot,ren,a₀.chosen]

end Replay
end NR15.Flag.Aux
