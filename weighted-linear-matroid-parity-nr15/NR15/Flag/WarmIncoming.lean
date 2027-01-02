import NR15.Flag.VesselPosition
import NR15.Flag.VesselSupply
import NR15.Flag.FoamOpen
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
local notation "p₀" => (Profile.sound r)
local notation "p₁" => (Profile.sound r')
local notation "boat₀" => ((((P₀,Fin.val a),n,H₀),w₀) : Wharf.Form F)
local notation "boat₁" => ((((P₁,Fin.val a'),n',H₁),w₁) : Wharf.Form F)
local notation "j₀" => (tip l)
local notation "j₁" => (tip (I l))


open Station.Menu

theorem take_incoming
    {j i : ℕ} {ξ : Mem ℕ} {E : Pullback F N} {Q : Mix.Reg F N}
    {T₀ : Mem (Station.Node F N)} {D₀ : Mem (Station.Stroke F N)}
    {addr : Cells d → ℕ}
    {W : Fin N → Fin N → F} {X : ∀ l, Fin (d l).n → Fin N → F}
    {Δ : ℤ} {pack : Bundle.Packet}
    (start : (D₀ i).start = Flood.beforeAt x E (Fold.bot a) (R.hub k) W Δ)
    (side : (D₀ i).side = Core.View.externalArms E (Fold.bot a) d u addr X)
    (dom : (T₀ i).chart.dom =
      (Chamber.node x E (Core.View.enter (Fold.bot a) d u W X pack Δ j)).chart.dom)
    (hub : R.hub k = Fold.hub p₀ a)
    (enters : Moor.incoming s (fun l => ξ l.val) T₀ D₀ i (i+1) ≤ Q) :
    Foam.lines s ξ (extension a p₀ u) (E (Fold.bot a+1) ∘ W) ⊔
      Core.View.externalArms E (Fold.bot a) d u addr X ≤ Q := by
  apply le_trans _ enters
  rintro b h₁ y₀ (⟨l,h,t,g,w⟩|m)
  · obtain ⟨m,k₀⟩ := mem_sdiff.mp h
    refine ⟨i,le_rfl,Nat.lt_succ_self _,.inr ⟨l,?_,?_,t,g,?_⟩⟩
    · rw [start,hub]; exact Fold.in_core.mp m
    · rw [dom]
      exact fun r => k₀ (mem_filter.mpr ⟨m,r⟩)
    rw [start]
    exact w
  refine ⟨i,le_rfl,Nat.lt_succ_self _,.inl ?_⟩
  rw [side]
  exact m

end NR15.Flag.Aux
