import NR15.Flag.WarmRaised
import NR15.Flag.WarmProlong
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


open Shadow.Screen

variable (v : Rigid z k z' k' σ I)
    {W : Fin N → Fin N → F} {W' : Fin M → Fin M → F}
    {X₀ : ∀ j, Fin (d j).n → Fin N → F}
    {X₁ : ∀ j, Fin (d' j).n → Fin M → F}
    (rows : ∀ i ∈ grove R k, W' (σ i) = send F σ (W i))
    (arms : ∀ l (i : Fin (d l).n) (j : Fin (d' (I l)).n), i.val = j.val → X₁ (I l) j = send F σ (X₀ l i))
    (ws : ∀ j : ChildrenAt z k, Physical x s (g+1) (childAt z k j) W)
    (hs : ∀ j, Under x (g+1) (childAt z k j) s (d j) (X₀ j))
local notation "source₀" => (Flood.inputs d W X₀)
local notation "source₁" => (Flood.inputs d' W' X₁)


variable {K₁ : ChildrenAt z' k' → ℕ} {A₁ : TagTree.Array}
    (larger : ∀ i, K₀ i ≤ K₁ (I i))
    (old : TagTree.Agrees A₀ A₁ n)
    (receipt : Arrived q K₀ tag X μ A₀ b)
    (later : TagTree.Agrees (block V n μ A₀ (h (R.hub k)).1).2.2 A₁ (n+b.result.n))

include c r r' same labels ren larger old b receipt later v rows arms ws hs
theorem revisit (ok : NR15.Root.TF.Sound F J)
    {t : ℕ} {X' : Packet} (i₀ : t = n) (i₁ : X' = X) :
    ∃ ne : Nonempty (Wing d' (I u)),
      letI := ne
      ∃ b' : View d' (I u) addr' t V,
        Core J d' (I u) addr' K₁ tag' t X' V μ A₁ ∧
        block V t μ A₁ (h' (R'.hub k')).1 =
          ((block V n μ A₀ (h (R.hub k)).1).1,(block V n μ A₀ (h (R.hub k)).1).2.1,A₁) ∧
        Arrived q' K₁ tag' X' μ A₁ b' ∧
        Cloned σ b.result b'.result ∧
        Bundle.issued (Bundle.delivery V t (h' (R'.hub k')).1) =
          Bundle.issued (Bundle.delivery V n (h (R.hub k)).1) ∧
        ∀ (i : Fin b.result.n) (i' : Fin b'.result.n), i.val = i'.val →
          Shadow.Screen.grow source₁ (W' (R'.hub k')) b'.rev i' =
            send F σ (Shadow.Screen.grow source₀ (W (R.hub k)) b.rev i) := by
  subst t X'
  letI : Nonempty (Wing d' (I u)) := (c.transport r r' v.toRelation same labels ren).exists_wing
  obtain ⟨a,h',b',e,f,_⟩ :=
    carried r r' v.toRelation c same labels ren b larger old receipt later v.length ok
  refine ⟨inferInstance,b',a,h',e,f,by rw [v.length],?_⟩
  exact raised r c same ren b b' v rows arms ws hs

end Core
end NR15.Flag.Aux
