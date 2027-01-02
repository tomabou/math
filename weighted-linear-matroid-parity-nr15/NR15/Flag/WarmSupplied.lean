import NR15.Flag.WarmServed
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
  {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {m' : ℕ}
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) (Fin m')}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : (Fin m') → K'} {pay' : (Fin m') → ℤ}
  {Y' : Publication F M (Fin m')}
  {y : Cabinet F} {g' : ℕ}

open NR15.Flag.Ordered.TF
variable [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N (Fin m)}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M (Fin m')}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']


open NR15.Tier NR53.Packing Bottom
variable {a : Fold.Slot x} {a' : Fold.Slot y} {P₀ P₁ : Fold.Panel F}
    (r : Profile P₀ x τ f) (r' : Profile P₁ y τ' f')
    (c : Bottom r.sound a A τ f pay Y T z q k)
    (c' : Bottom r'.sound a' A' τ' f' pay' Y' T' z' q' k')
    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u l : ChildrenAt z k} {a₁ : Fold.Slot x} {a₂ : Fold.Slot y}
    (v : Relation z k z' k' σ I)
    {w : Log} {hit : Set (Fin N)}
    (g₀ : Growing N x 0) (a₀ : Retained x y w σ hit)
    (t : Ridge.Lift r.sound r'.sound w σ a a')
    {n n' : ℕ} {H₀ H₁ : Mem Card} {w₀ w₁ : Wharf.Route}
    (leg : Legs x w σ P₀ P₁ w₀.1 w₁.1)
local notation "p₀" => (Profile.sound r)
local notation "p₁" => (Profile.sound r')
local notation "boat₀" => ((((P₀,Fin.val a),n,H₀),w₀) : Wharf.Form F)
local notation "boat₁" => ((((P₁,Fin.val a'),n',H₁),w₁) : Wharf.Form F)
local notation "j₀" => (tip l)
local notation "j₁" => (tip (I l))

open NR15.Flag.Numerical
variable {Q₀ : Mix.Reg F N} {Q₁ : Mix.Reg F M}
    {π : (Fin N → F) →ₗ[F] (Fin M → F)}


/-- Matching lower-rank descendants and permanent wires needed by one retained step.
The physical row table is matched separately on the extension. -/
structure Supplied (p : Level.Sound N x) (p' : Level.Sound M y) (w : Log)
    (σ : Fin N → Fin M) (π : (Fin N → F) →ₗ[F] (Fin M → F))
    (a : Fold.Slot x) (a' : Fold.Slot y) (Q₀ : Mix.Reg F N) (Q₁ : Mix.Reg F M)
    (code : Epoch.Codes) (H₀ H₁ : Mem Card) : Prop where
  low : ∀ i ∈ Fold.Core p a, WireAt Q₀ Q₁ π (Epoch.raw code i.val)
  access : ∀ u u', Fold.Child p a u → Fold.Child p' a' u' →
    Ridge.rank p u < Ridge.rank p a → Ridge.Lift p p' w σ u u' →
    (H₁ u'.val).1 = (H₀ u.val).1 ∧
    ∀ i ∈ Crossing.support (H₀ u.val).1 false, WireAt Q₀ Q₁ π i

variable {z₀ z₁ : Mem Card} {code : Epoch.Codes}
include r r' g₀ a₀ t
theorem Supplied.replace (old : Supplied p₀ p₁ w σ π a a' Q₀ Q₁ code z₀ z₁)
    (old₀ : ∀ h, Ridge.rank p₀ h < Ridge.rank p₀ a → H₀ h.val = z₀ h.val)
    (old₁ : ∀ h, Ridge.rank p₁ h < Ridge.rank p₁ a' → H₁ h.val = z₁ h.val) :
    Supplied p₀ p₁ w σ π a a' Q₀ Q₁ code H₀ H₁ := by
  refine ⟨old.low,?_⟩
  intro u u' a b e l
  have e' : Ridge.rank p₁ u' < Ridge.rank p₁ a' := by
    rw [l.level p₀ p₁ g₀ a₀,t.level p₀ p₁ g₀ a₀]
    exact e
  rw [old₀ u e,old₁ u' e']
  exact old.access u u' a b e l

include leg v c c'
theorem Relation.side_supply
    (old : Supplied p₀ p₁ w σ π a a' Q₀ Q₁ w₀.1 H₀ H₁)
    (best : Best p₀ a z k u) (b : l ≠ u) :
    Wharf.Served Q₀ Q₁ π boat₀ boat₁ (name l) (name (I l)) := by
  apply served r r' c c' v g₀ a₀ t leg old.low
  intro j j' d d' e w
  apply old.access j j' d d' _ w
  apply lt_of_le_of_ne (Ridge.within_rank d.sub)
  intro eq
  exact b (distinguish (congrArg Fin.val
    (e.symm.trans (best.2 j (Ridge.same_child ⟨d,eq.symm⟩)))))

end NR15.Flag.Aux
