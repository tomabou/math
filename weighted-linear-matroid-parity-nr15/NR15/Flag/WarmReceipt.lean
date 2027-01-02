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
local notation "zone₁" => (extension a' p₁ (I u))
local notation "table₀" => (Foam.lines s s₀ zone₀ (world₀ ∘ D₀))
local notation "table₁" => (Foam.lines s' s₁ zone₁ (world₁ ∘ D₁))
local notation "addr₀" => (Wharf.addr boat₀ d Bottom.name)
local notation "addr₁" => (Wharf.addr boat₁ d' Bottom.name)
local notation "outside₀" => (Core.View.externalArms E (Fold.bot a) d u addr₀ X₀)
local notation "outside₁" => (Core.View.externalArms E' (Fold.bot a') d' (I u) addr₁ X₁)
local notation "input₀" => (Core.View.enter (Fold.bot a) d u D₀ X₀ (Wharf.target boat₀) Δ₀ n)
local notation "input₁" => (Core.View.enter (Fold.bot a') d' (I u) D₁ X₁
  (Wharf.target boat₁) Δ₁ n')
local notation "paired₀" => (Vessel.Coupled x y E E' σ π input₀ input₁)


variable {B₀ B₁ : TagTree.Array}
    {θ₀ : ∀ l, (d l).Slot → Fin N} {θ₁ : ∀ l, (d' l).Slot → Fin M}
    (mans : ∀ l, Manifest x Y s (Fold.bot a+1) (tip l) (d l)
      (fromBook (P₀,a.val) H₀ (name l)) B₀ n (amount r a z k (limit r.sound) l) (θ₀ l))
    (mans' : ∀ l, Manifest y Y' s' (Fold.bot a'+1) (tip l) (d' l)
      (fromBook (P₁,a'.val) H₁ (name l)) B₁ n' (amount r' a' z' k' (limit r'.sound) l) (θ₁ l))
    (spec : Wharf.Spec ((((P₀,a.val),n,H₀),w₀)) d name u (Ridge.rank r.sound a))
    (spec' : Wharf.Spec ((((P₁,a'.val),n',H₁),w₁)) d' name (I u) (Ridge.rank r'.sound a'))
    (due : n = Wharf.beginAt w₀)
    (due' : n' = Wharf.beginAt w₁)
    (here : n' = n)
    (common : TagTree.Agrees B₀ B₁ n)
    (dye : Paint x s) (dye' : Paint y s')
    (ws : ∀ j : ChildrenAt z k, Physical x s (Fold.bot a+1) (tip j) D₀)
    (hs : ∀ j, Under x (Fold.bot a+1) (tip j) s (d j) (X₀ j))
    (hs' : ∀ j, Under y (Fold.bot a'+1) (tip j) s' (d' j) (X₁ j))



variable {out : Copper.Reply F} {J : Relay.Solver F}
    (ok : NR15.Root.TF.Sound F J)
    [Nonempty (Wing d u)] (b : Core.View d u (Wharf.addr ((((P₀,Fin.val a),n,H₀),w₀) : Wharf.Form F) d Bottom.name) (Wharf.beginAt w₀) out.1.1)
    (kept : Keeps r a (limit r.sound) q d u J B₀ w₀ n H₀ out b)
    (later : TagTree.Agrees out.2.2.2.2 B₁ (n + b.result.n))
    (rig : Rigid z k z' k' σ I)
    (η : Mem F)
local notation "sheet₀" => (Prod.fst (Prod.fst out))
local notation "warmed₀" =>
  (((sheet₀,η),Prod.fst (Prod.snd out),Prod.fst (Prod.snd (Prod.snd out)),Prod.fst (Prod.snd (Prod.snd (Prod.snd out))),B₁) : Copper.Reply F)
local notation "exit₀" => (fun α => Core.View.exit b (Fold.bot a) D₀ X₀ α)
local notation "exit₁" => (fun b₁ α => Core.View.exit b₁ (Fold.bot a') D₁ X₁ α)

namespace Relation

include r r' c c' mans mans' due due' here common dye dye' ws hs
include b kept later ok rig g₀ a₀ t η
theorem new_receipt
    (same : ∀ i, Cloned σ (d i) (d' (I i)))
    (labels : ∀ i, Agreed Fin.val Fin.val (d i) (d' (I i)))
    (ren : ∀ i, addr₁ (reindex same i) = addr₀ i)
    (hub : Wharf.target boat₁ = Wharf.target boat₀)
    (rows : ∀ i ∈ grove R k, D₁ (σ i) = send F σ (D₀ i))
    (arms : ∀ j (i : Fin (d j).n) (i' : Fin (d' (I j)).n), i.val = i'.val →
      X₁ (I j) i' = send F σ (X₀ j i)) :
    ∃ ne : Nonempty (Wing d' (I u)),
      letI := ne
      ∃ b' : Core.View d' (I u) addr₁ (Wharf.beginAt w₁) sheet₀,
        Keeps r' a' (limit p₁) q' d' (I u) J B₁ w₁ n' H₁ warmed₀ b' ∧
        Cloned σ b.result b'.result ∧
        ∀ α β,
          (Core.View.exit b' (Fold.bot a') D₁ X₁ β).packet =
            (Core.View.exit b (Fold.bot a) D₀ X₀ α).packet ∧
          Vessel.Aligned x σ (Core.View.exit b (Fold.bot a) D₀ X₀ α)
            (Core.View.exit b' (Fold.bot a') D₁ X₁ β) := by
  have m := scene r dye c mans
  have m' := scene r' dye' c' mans'
  have g := money r r' c c' rig.toRelation g₀ a₀ t
  have start := due'.symm.trans (here.trans due)
  obtain ⟨code,r₁,w,h₁⟩ := kept
  rw [w] at later
  have step : TagTree.Agrees (Core.block sheet₀ (Wharf.beginAt w₀) out.2.1 B₀ (h (R.hub k)).1).2.2 B₁
      (Wharf.beginAt w₀+b.result.n) := by
    rw [show Wharf.beginAt w₀ + b.result.n = n + b.result.n from congrArg (· + b.result.n) due.symm]
    exact later
  have old : TagTree.Agrees B₀ B₁ (Wharf.beginAt w₀) := by rw [← due];exact common
  obtain ⟨ne,b',core,block,r₂,data,packet,raised⟩ :=
    Core.revisit m m' code same labels ren b rig rows arms ws hs g old r₁ step ok start hub
  refine ⟨ne,b',⟨core,r₂,?_,fun _ _ => rfl⟩,data,?_⟩
  · exact (congrArg (fun i => (Prod.fst i, Prod.fst (Prod.snd i), B₁)) w).trans block.symm
  intro α β
  refine ⟨packet,?_,raised⟩
  intro i h
  have h' : i ∈ Fold.Core p₀ a := by
    rw [Fold.in_core,←c.here]; exact h
  exact Rigid.pumped m rig rows ws i (c.site.mp h')

end Relation
end NR15.Flag.Aux
