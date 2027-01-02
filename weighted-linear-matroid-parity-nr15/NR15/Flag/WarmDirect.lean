import NR15.Flag.AuxComplete
import NR15.Flag.SpectrumBasis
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
  {x : Cabinet F} {g : ℕ}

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
  {y : Cabinet F} {g' : ℕ}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)


open Bundle NR15.Root.Flag
variable {J : Relay.Solver F}
    {addr : Cells d → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {n : ℕ} {X : Packet} {V : Roster.Sheet F} {μ : Mem ℕ} {A₀ : TagTree.Array}
    (c : Core J d u addr K₀ tag n X V μ A₀)

    {addr' : Cells d' → ℕ}
    {tag' : L' → ℕ}
    (same : ∀ i, Cloned σ (d i) (d' (I i)))
    (labels : ∀ i, Agreed tag tag' (d i) (d' (I i)))
    (ren : ∀ i, addr' (reindex same i) = addr i)


namespace Core
variable [Nonempty (Wing d u)] (b : View d u addr n V)


open Shadow.Screen NR15.Flag.Numerical

/- Replaying the wire packet on untruncated inputs gives the same
linear combinations on the two sides of the renumbering. -/
theorem View.actual (w : Cells d → Fin N → F) (φ : Dual F (Fin N → F))
    (M₀ : Mem F) (e : ∀ i, M₀ (addr i) = φ (w i)) (i : Fin b.result.n)
    (t : Function.Injective addr) (cap : ∀ j, addr j < n) :
    Script.change (Issue.stage (Roster.board V,false,n)) M₀
        (Issue.after (Issue.view (Roster.board V,false,n)) i.val) =
      φ (Shadow.Screen.direct w b.rev i) := by
  refine (b.cable.written_value b.bill.valid t cap (Y:=φ ∘ w)
    (fun i _ => e i) (exposed_arms d u) i (Or.inl rfl)).trans ?_
  change (φ ∘ w) ⬝ᵥ b.rev.cols i = _
  change (φ ∘ w) ⬝ᵥ b.rev.cols i = φ (∑ x, b.rev.cols i x • w x)
  simp only [map_sum,map_smul,Function.comp_apply,dotProduct,smul_eq_mul,mul_comm]

variable [Nonempty (Wing d' (I u))]
    (b' : View d' (I u) addr' n V)

include c same b b' ren
theorem View.actual_transport
    {W : Cells d → Fin N → F} {W' : Cells d' → Fin M → F}
    (e : ∀ i, W' (reindex same i) = send F σ (W i))
    (i : Fin b.result.n) (i' : Fin b'.result.n) (h : i.val = i'.val) :
    Shadow.Screen.direct W' b'.rev i' = send F σ (Shadow.Screen.direct W b.rev i) := by
  have lim (j : Cells d') : addr' j < n := by
    obtain ⟨l,rfl⟩ := (reindex same).surjective j
    rw [ren]
    exact c.limit l
  have inj : Function.Injective addr' := by
    intro a b q
    obtain ⟨l,rfl⟩ := (reindex same).surjective a
    obtain ⟨t,rfl⟩ := (reindex same).surjective b
    rw [ren,ren] at q
    exact congrArg _ (c.inj q)
  funext j
  let φ := coord F j
  let ψ := φ.comp (send F σ)
  let M₀ : Mem F := Function.extend addr (ψ ∘ W) (fun _ => 0)
  have r (l : Cells d) : M₀ (addr l) = ψ (W l) := c.inj.extend_apply _ _ l
  have r' (l : Cells d') : M₀ (addr' l) = φ (W' l) := by
    obtain ⟨k,rfl⟩ := (reindex same).surjective l
    rw [ren,e]
    exact r k
  have x := b.actual W ψ M₀ r i c.inj c.limit
  rw [h] at x
  exact (b'.actual W' φ M₀ r' i' inj lim).symm.trans x

end Core
end NR15.Flag.Aux
