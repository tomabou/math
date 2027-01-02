import NR15.Flag.LinerEnter
import NR15.Flag.VesselEquipped
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {a : Fold.Panel F} {U : Type} {job : Reprice.Task U N} {f : Fin m → U}
    {q q₀ q₁ : Fold.Slot x}

variable {δ : ℝ} {C : Relay.Solver F} {A : Matrix (Fin N) (Fin N) F}
    {r : Profile a x job f} {pay : Fin m → ℤ}
    {s : Fin N → ℤ} {V : Publication F N (Fin m)}
    {ξ σ τ : Mem ℕ} {code : Epoch.Codes}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {E : Pullback F N} {Ψ : ℕ → Dual F (Fin N → F)}
    {alt : Alt A} {clock₀ cut : ℕ}
    {Y₀ : Fin N → Fin N → F} {P Q : Mix.Reg F N}
    {z₀ : Mem Card} {Z : TagTree.Array} {G L₀ L₂ : Grid F} {M₀ : Mix.Shelf}
    {seed : Chamber.Cell F N m}

variable (env : Atlas δ C A r pay s V ξ σ τ code t₀ pick E Ψ alt R h S L J l clock₀)
    (ready₁ : Supply a p q V s E Ψ ξ Y₀ P Q code t₀ z₀ Z cut L₀)
    (first : Beat p q q₀ false 0)
    (skiff : Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q seed)
    (clear : Mix.Away P (Mix.armShelf seed.packet))
    (index₀ : Mix.Indexed M₀ P)
    (valid : Mix.consistent P)
    (old : Mix.Covers (Wedge.Form.val (matrixForm alt)) P P G)

local notation "aim₀" => (Sail.heading code p t₀ pick q₀)
local notation "dock₀" => (Wharf.beginAt aim₀)
local notation "uid₀" => (fun i : Fin N => ξ i.val)
local notation "first₀" => (Sail.sailing a z₀ aim₀ q₀)
local notation "chart₀" => ((Ridge.index x,σ,τ,code) : Sail.Chart F)
local notation "agenda₀" => ((chart₀,a,z₀,ξ,Level.count x) : Sail.Agenda F)
local notation "survey₀" => ((agenda₀,Sail.plan (Ridge.index x,q.val)) : Sail.Survey F)
local notation "header₀" => (head survey₀ (lists x a) (S*h) l)
local notation "crew₀" => (Sail.peers p q s E ξ Q Y₀ agenda₀ pick)
local notation "list₀" => (Sail.listing survey₀)
local notation "form₀" => (Wedge.Form.val (matrixForm alt))
local notation "table₁" => (Mix.armShelf (Chamber.Cell.packet seed))
local notation "alias₁" => (cargo E seed)
local notation "join₁" => (Mix.union M₀ table₁)
local notation "pre₁" => (P ⊔ alias₁)
local notation "key₁" => (Splice.mark first₀)
local notation "aud₁" => (Splice.audience (Fold.book x,Fin.val q₀))
local notation "tests₁" => (Mix.Relabel.tests aud₁ table₁ key₁ L₀)
local notation "cover₁" => (Mix.Relabel.copy M₀ table₁ key₁ G)
local notation "new₁" => (Ramp.refill p q (Prod.fst code) t₀ 0 E seed)
local notation "stand₁" => (resting (Chamber.Cell.pivot seed) new₁)
local notation "inv₁" =>
  (Inv C A r pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z tests₁ seed J l header₀)

variable {d c : Bool} {v : Fin N → F}
variable {T₀ : Mem (Station.Node F N)} {D₀ : Mem (Station.Stroke F N)}
    {x₀ : State F}
    (init₁ : T₀ 0 = Ramp.refill p q code.1 t₀ 0 E seed)
local notation "all₁" => (Ramp.Rack.scope crew₀ 0 (Ridge.finish p q))
local notation "start₁" => ((header₀,live z₀ Z tests₁ seed,startup F (Chamber.Cell.packet seed)) : State F)
local notation "arg₁" => ((((agenda₀,Fin.val q),lists x a,S*h,l),Z,M₀,G,L₀) : Liner.Request F)
local notation "task₁" => (((Fold.book x,Fin.val q₀),(M₀,table₁),first₀,G,L₀) : Splice.Input F)

include env skiff in
theorem Atlas.read_at :
    Wharf.packet first₀ (Wharf.center aim₀) = seed.packet := by
  have e := env.inc (Fold.bot q₀) (Nat.zero_le _) (Fold.hub p q₀)
    (Fold.wide (Fold.depth p q₀) le_rfl)
  obtain ⟨U,H,u,D,R,y,h,P,T,z₁,q₁,v₁,_,_⟩ := env.walk.step _ (Nat.zero_le _) ⟨_,e⟩
  have y₁ := v₁.same (Fold.in_core.mp (Fold.bottom p q₀))
  have c : Bottom p q₀ A job f pay V T z₁ q₁ (R.ofAxis (Fold.hub p q₀)) :=
    ⟨v₁,y₁,by rw [y₁];exact e⟩
  obtain ⟨j,_,t⟩ := Bottom.elect r c (env.worth q₀)
  rw [skiff.list]
  have e : Wharf.center aim₀ = Bottom.name j := congrArg Fin.val t.symm
  change _ = (Deck.row (Wharf.cargo first₀) (Wharf.center aim₀)).2
  rw [e]
  exact congrArg Prod.snd (Bottom.at_row (U₀:=z₀) (p₀:=aim₀) (n:=dock₀) r c j).symm

include env first
theorem Atlas.route :
    Liner.route arg₁ = first₀ := by
  have e : Liner.startAt arg₁ = (q₀.val,false) := (Sail.locate first).2
  rw [Liner.route,e]
  exact Sail.routing env.stamp env.focus q₀

include skiff
theorem Atlas.packet :
    Liner.packet arg₁ = seed.packet := by
  change Wharf.packet (Liner.route arg₁) (Wharf.center (Liner.route arg₁).2) = _
  rw [env.route first]
  exact env.read_at skiff

theorem Atlas.request :
    Liner.request arg₁ = task₁ := by
  have e : Liner.startAt arg₁ = (q₀.val,false) := (Sail.locate first).2
  rw [Liner.request,Liner.side,env.packet first skiff,e,env.route first]
  rfl

theorem Atlas.enter :
    Liner.enter arg₁ = ((join₁,table₁,cover₁),start₁) := by
  rw [Liner.enter,Liner.state,Liner.side,env.request first skiff,
    env.packet first skiff,env.route first,live,skiff.empty,skiff.bound]
  rfl

end NR15.Flag.Aux.Vessel
