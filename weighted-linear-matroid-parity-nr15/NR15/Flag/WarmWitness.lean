import NR15.Flag.VesselBoarded
import NR15.Flag.WarmRelayed
import NR15.Flag.WarmRenew
import NR15.Flag.WarmIncoming
import NR15.Flag.VesselWitness
import NR15.Flag.WarmReply
import NR15.Flag.WarmSupplied
import NR15.Flag.WarmIdentify
import NR15.Flag.WarmReceipt
import NR15.Flag.WarmServed
import NR15.Flag.WarmRevisit
import NR15.Flag.HarborFire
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
    {u' : ChildrenAt z' k'} {I : ChildrenAt z k ≃ ChildrenAt z' k'}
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
local notation "boat₁" => ((((P₁,Fin.val a'),(Wharf.beginAt w₁),H₁),w₁) : Wharf.Form F)
local notation "j₀" => (tip l)
local notation "j₁" => (tip (I l))

variable {Q₀ : Mix.Reg F N} {Q₁ : Mix.Reg F M}
    {π : (Fin N → F) →ₗ[F] (Fin M → F)}


variable {s₀ : Mem ℕ} {s₁ : Mem ℕ}
    {D₀ : Fin N → Fin N → F} {D₁ : Fin M → Fin M → F}
    {X₀ : ∀ j, Fin (d j).n → Fin N → F}
    {X₁ : ∀ j, Fin (d' j).n → Fin M → F}
    {E : Pullback F N} {E' : Pullback F M}
    {tableL : Mix.Reg F N} {tableR : Mix.Reg F M}
    {Y₀ : Fin N → Fin N → F} {Y₁ : Fin M → Fin M → F}
    {Δ₀ Δ₁ : ℤ}
    (box : Subtable tableL s₀ Q₀ Y₀) (box' : Subtable tableR s₁ Q₁ Y₁)
    (route : Ridge.Exchange x y r.sound a a' E E' σ π)
    (time : Fold.top a + Fold.bot a' = Fold.top a' + Fold.bot a)

local notation "t₀" => (Fold.bot a + 1)
local notation "t₁" => (Fold.bot a' + 1)
local notation "world₀" => (E t₀)
local notation "world₁" => (E' t₁)
local notation "zone₀" => (extension a p₀ u)
local notation "zone₁" => (extension a' p₁ u')
local notation "table₀" => (Foam.lines s s₀ zone₀ (world₀ ∘ D₀))
local notation "table₁" => (Foam.lines s' s₁ zone₁ (world₁ ∘ D₁))
local notation "addr₀" => (Wharf.addr boat₀ d Bottom.name)
local notation "addr₁" => (Wharf.addr boat₁ d' Bottom.name)
local notation "outside₀" => (Core.View.externalArms E (Fold.bot a) d u addr₀ X₀)
local notation "outside₁" => (Core.View.externalArms E' (Fold.bot a') d' u' addr₁ X₁)
local notation "input₀" => (Core.View.enter (Fold.bot a) d u D₀ X₀ (Wharf.target boat₀) Δ₀ n)
local notation "input₁" => (Core.View.enter (Fold.bot a') d' u' D₁ X₁
  (Wharf.target boat₁) Δ₁ (Wharf.beginAt w₁))
local notation "paired₀" => (Vessel.Coupled x y E E' σ π input₀ input₁)


variable {B₀ B₁ : TagTree.Array}
    {θ₀ : ∀ l, (d l).Slot → Fin N} {θ₁ : ∀ l, (d' l).Slot → Fin M}
    {out : Copper.Reply F} {J : Relay.Solver F}
    (ok : NR15.Root.TF.Sound F J)
    (dye : Paint x s) (dye' : Paint y s')
    (shade : ∀ i, Aux.survives x w i → s' (σ i) = s i)
    (old : Supplied r.sound r'.sound w σ π a a' Q₀ Q₁ w₀.1 H₀ H₁)
    (η : Mem F)
local notation "sheet₀" => (Prod.fst (Prod.fst out))
local notation "warmed₀" =>
  (((sheet₀,η),Prod.fst (Prod.snd out),Prod.fst (Prod.snd (Prod.snd out)),Prod.fst (Prod.snd (Prod.snd (Prod.snd out))),B₁) : Copper.Reply F)

variable {W₀ W₁ : Chamber.Cell F N m} {V₀ : Chamber.Cell F M m'}
    {i₀ : ℕ} {T₀ : Mem (Station.Node F N)} {S₀ : Mem (Station.Stroke F N)}
    {slots : Fold.Slot y → ℕ}
    (witness : Vessel.Black r a A pay s Y J w₀ B₀ H₀ W₀ W₁ out E (S₀ i₀))
    (ready : Chamber.Live x Y s W₁)
    (common : TagTree.Agrees B₀ B₁ W₀.limit)
    (later : TagTree.Agrees out.2.2.2.2 B₁ W₁.limit)
    (dom : (T₀ i₀).chart.dom = (Chamber.node x E W₀).chart.dom)
    (enters : Station.Menu.Moor.incoming s (fun l => s₀ l.val) T₀ S₀ i₀ (i₀+1) ≤ tableL)
    (prior : Wharf.last w₁ = Wharf.last w₀)
    (base : Wharf.base w₁ = Wharf.base w₀)
    (here : Wharf.beginAt w₁ = Wharf.beginAt w₀)
    (moving : ∀ i ∈ Fold.Core r.sound a \ Fold.Cell r.sound a W₀.pivot,
      Y₁ (σ i) = π (Y₀ i))
    (board : Boarded r' a' Y' u' H₁ w₁ B₁ E' s₁ slots V₀ tableR d' θ₁ D₁ X₁)

local notation "present₁" => (Core.View.enter (Fold.bot a') d' u' D₁ X₁
  (Wharf.target boat₁) (Chamber.Cell.shift V₀) (Wharf.beginAt w₁))


include r r' c' ok dye dye' g₀ a₀ t shade old leg route prior base here box box' moving
include η witness ready common later dom enters board

theorem witness_renewed
    (inside : Vessel.Coupled x y E E' σ π W₀ present₁) :
    ∃ ne : Nonempty (Wing d' u'),
      letI := ne
      ∃ b' : Core.View d' u' addr₁ (Wharf.beginAt w₁) sheet₀,
        Keeps r' a' (limit p₁) q' d' u' J B₁ w₁ (Wharf.beginAt w₁) H₁ warmed₀ b' ∧
        ∀ β, Vessel.Relayed x y E E' σ π W₁ (Core.View.exit b' (Fold.bot a') D₁ X₁ β) := by
  obtain ⟨U,H,fu,D,R,p,h,P,T,z,q,k,u,d,ne,θ,b,c,best,mans,spec,kept,
    data₀,data₁,packet₀,packet₁,limit₀,limit₁,D₀,X₀,ws,hs,front,post,side,start⟩ := witness
  let _ := fu
  let _ := ne
  rw [limit₀] at common
  rw [limit₁] at later
  have e : W₀.pivot = tip u := congrArg Chamber.Cell.pivot front
  rw [e] at moving
  rw [front] at dom inside
  have adm := take_incoming r start side dom c.here enters
  obtain ⟨ne',b',a₁,data,outcome⟩ :=
    Relation.renew_reply r r' c c' g₀ a₀ t leg box box' route (t.length p₀ p₁)
      mans board.marks spec board.layout rfl rfl here common dye dye' ws hs board.values
      ok b kept later η shade old best prior base inside adm board.included moving
  refine ⟨ne',b',a₁,?_⟩
  intro β
  have f := outcome W₁.shift β
  rw [← post] at f
  exact Vessel.Aligned.at_bottom route ready g₀ a₀ t f.2
    ((congrArg Chamber.Cell.pivot post).trans c.here) c'.here
    (congrArg Chamber.Cell.level post) rfl f.1
    (by rw [data₁];exact data)
    (by rw [limit₁];exact congrArg₂ Nat.add here data.width.symm)

end NR15.Flag.Aux
