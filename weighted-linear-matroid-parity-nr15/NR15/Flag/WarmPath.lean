import NR15.Flag.WarmSuffix
import NR15.Flag.WarmBoard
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
local notation "end₁" => (Ridge.finish p q)
local notation "length₁" => (Ridge.finish p q - t)
local notation "work₁" => (Cascade.Solve (act C δ) (Ramp.Bridge.move view δ))
local notation "cut₁" => (Ramp.toll δ (Prod.fst code) R h S L p q (Ramp.law D₀) 0 t length₁)
local notation "full₁" => (Ramp.price δ (Prod.fst code) R h S L p q)
local notation "depth₁" => (logFactor (S*h)+1)
local notation "request₁" => (((t,length₁,G),x₀) : Task F)



variable {ref₀ : Mem ℕ} {past₀ : Cassette.History F}
  (room : ∀ c, (Mix.get M₀ c).1 + 2*Cloth.width code.1 R c ≤ S*Cloth.width code.1 R c)
local notation "arg₁" => ((((agenda₀,Fin.val q),lists x a,S*h,l),Z,M₀,G,L₀) : Liner.Request F)
local notation "input₁" => ((arg₁,k,ref₀,past₀) : Warm.Pass F)
local notation "bound₁" => (Warm.tally δ (Prod.fst code) R h S L p q t + 1)
local notation "rate₁" => ((Liner.rate (Prod.fst code) R h S p q:ℕ) : ℝ)
local notation "gates₁" => ((ite (t = 0) (join₁,cover₁) (M₀,G)) : Mix.Shelf × Grid F)
local notation "price₁" => (max rate₁ bound₁)

namespace Warm

def dispatch (b : Aboard F) : Task F := ((b.2.1,b.2.2.1.1.1.2.1-b.2.1,b.1.2),b.2.2)

def path (C : Relay.Solver F) (δ : ℝ) (a : Pass F) (y : Aboard F) (w : ℝ) :=
  ∃ x, board δ a (y.1,y.2.1,x) w ∧
    ∃ v ≤ w, Cascade.Solve (act C δ) (Ramp.Bridge.move view δ)
      (dispatch (y.1,y.2.1,x)) y.2.2 v

theorem path.one {a : Pass F} {b : Aboard F} {w : ℝ} (z : path C δ a b w) : 1 ≤ w := by
  obtain ⟨_,⟨⟨_,d,v⟩,_⟩,_⟩ := z
  exact v.trial.one.trans d

theorem paid_path (C : Relay.Solver F) (e : 0 < δ) : Bill F (path C δ) := by
  apply Bill.uniform
  intro I x y T z
  have b : Budget T := fun i => (z i).one
  choose u f g using z
  choose v k h using g
  have p := (paid_board e).paid f
  have next := p.thenFixed (show Fixed F (dispatch (F:=F)) by circuit) b
  exact p.fst.pair (p.snd.fst.pair (next.seq (((paid_suffix C e).paid h).mono k)))

theorem nil (δ : ℝ) (ref₀ : Mem ℕ) (past₀ : Cassette.History F) (x : State F) :
    replay δ ((0,ref₀,past₀),x) x 1 := ⟨0,by norm_num,Run.Walk.nil _⟩

end Warm

include env ready₁ first skiff room
variable (count₁ : k ≤ pos p q+1)
    (slot₁ : Ridge.time p q k = t)
    (replay₁ : Warm.replay δ ((t,ref₀,past₀),(((head ((((((Ridge.index x,σ,τ,code) : Sail.Chart F),a,z₀,ξ,Level.count x) : Sail.Agenda F),Sail.plan (Ridge.index x,q.val)) : Sail.Survey F) (lists x a) (S*h) l),live z₀ Z (Mix.Relabel.tests (Splice.audience (Fold.book x,Fin.val q₀)) (Mix.armShelf (Chamber.Cell.packet seed)) (Splice.mark (Sail.sailing a z₀ (Sail.heading code p t₀ pick q₀) q₀)) L₀) seed,startup F (Chamber.Cell.packet seed)) : State F)) x₀
      (Warm.tally δ code.1 R h S L p q t + 1))
include count₁ slot₁ replay₁

theorem Atlas.board {w : ℝ} (h₁ : price₁ ≤ w) :
    Warm.board δ input₁ (gates₁,t,x₀) w := by
  have h₂ : Warm.count input₁ = t := (Sail.prior count₁).trans slot₁
  have h₃ : Warm.prepare input₁ = (gates₁,(t,ref₀,past₀),start₁) := by
    rw [Warm.prepare,h₂]
    dsimp only
    rw [env.enter first skiff]
    rfl
  exact ⟨⟨rate₁,(le_max_left _ _).trans h₁,env.warm_ready ready₁ first skiff room⟩,
    count₁.trans_eq (index_len p q).symm, (congrArg Prod.fst h₃).symm,h₂.symm,
    ⟨bound₁,(le_max_right _ _).trans h₁,by rw [h₃];exact replay₁⟩⟩

include clear
theorem Atlas.path (start : inv₁ t T₀ D₀ x₀)
    (active : Moor.Active form₀ (Ramp.Rack.scope crew₀ t length₁)
      (Moor.current s uid₀ T₀ t) gates₁.2) :
    ∃ T₁ D₁ x₁, inv₁ end₁ T₁ D₁ x₁ ∧
      Ramp.Preserve t T₀ T₁ D₀ D₁ (view x₀).2.1 (view x₁).2.1 ∧
      Warm.path C δ input₁ (gates₁,t,x₁)
        (max price₁ (full₁ (Ramp.law D₁) depth₁ t length₁)) := by
  have src := seeded first skiff (env.hears ready₁ first skiff clear)
  obtain ⟨T₁,D₁,x₁,w,u,y⟩ := env.suffix ready₁ src start active
  refine ⟨_,_,_,w,u,x₀,env.board ready₁ first skiff room count₁ slot₁ replay₁ (le_max_left _ _),
    _,le_max_right _ _,?_⟩
  have same : x₀.1 = header₀ := by obtain ⟨_,_,_,_,_,_,_,rfl⟩ := start; rfl
  have k : Warm.dispatch (gates₁,t,x₀) = ((t,length₁,gates₁.2),x₀) := by
    dsimp only [Warm.dispatch]
    rw [same]
    change ((t,(Sail.plan (Ridge.index x,q.val)).1-t,gates₁.2),x₀) = _
    rw [Sail.last (p:=p)]
  rw [k]
  exact y
end NR15.Flag.Aux.Vessel
