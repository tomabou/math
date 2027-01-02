import NR15.Flag.StationFrame
import NR15.Flag.BeamColor
/-! The two staging procedures use exactly the same physical
and arm registry at their common boundary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)


namespace Flood
open NR15.Flag.Aux TF Bundle
variable {E₀ : Pullback F N} {uid : Fin N → ℕ} {e : Sluice.Entry F}
    {t₀ t₁ : ℤ}
    {a₀ : Alt A} (h₀ : Tide x A τ f pay s Y a₀ E₀ 0) (v₀ : Level.Sound N x)
    {d₀ D₀ : Ledger F N L} {X : Fin d₀.n → Fin N → F}
    {P₁ : Bundle.Packet} {b l : ℕ}


def atNode (x : Cabinet F) (E : Pullback F N) (g : ℕ) (j : Fin N)
    (W : Fin N → Fin N → F) (t : ℤ) (d : Ledger F N L) (X : Fin d.n → Fin N → F)
    (P : Bundle.Packet) (n : ℕ) : Station.Node F N :=
  ⟨surface x E g j W t,P,Crossing.lookup P (E g ∘ X),n⟩

theorem below (st : Bundle.Stores d₀ P₁)
    (lo : ∀ i : Fin d₀.n, name P₁ i.val < b) (k : ℕ)
    (m : k ∈ Crossing.support P₁ false) : k < b := by
  obtain ⟨i,v,_,rfl⟩ := mem_pool.mp m
  exact lo ⟨i,v.trans_eq st.len⟩

variable [Fintype L]
include h₀ v₀ in
theorem ready_node (g : ℕ) (j : Fin N)
    (ws : Physical x s g j W) (v : Under x g j s d₀ X)
    (st : Bundle.Stores d₀ P₁)
    (lo : ∀ i : Fin d₀.n, name P₁ i.val < b) :
    Station.Ready s (atNode x E₀ g j W t₀ d₀ X P₁ b) :=
  ⟨surface_color h₀ v₀ ws,
   fun _ m => Mix.ledger_tint st (fun i => under_color h₀ v₀ v i) m,
   below st lo⟩

end Flood
end NR15.Flag.Ordered

