import NR15.Flag.VesselStart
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
variable {X₀ : Mem (Chamber.Cell F N m)} {H : Mem Card} {B : TagTree.Array}
    {L₁ : Grid F} {w₀ : Cassette.Record F} {W₀ : Chamber.Cell F N m}
    {D : Station.Stroke F N} {B' : Mem (Mix.Reg F N)}

local notation "end₁" => (Ridge.finish p q)
local notation "after₁" => (X₀ end₁)
local notation "state₁" => ((header₀,live H B L₁ after₁,w₀) : State F)
variable (done₁ : Position C A r pay s V ξ code t₀ pick E Ψ q B'
      cut z₀ Z L₂ seed J l (Ridge.finish p q) T₀ D₀ X₀ H B L₁ w₀)
    (cf : Coffer p code.1 t₀ s ξ E V Ψ q (Ridge.late q) W₀ D B L₁)
local notation "body₁" => (Fold.Body p q)

def rows (p : Level.Sound N x) (q : Fold.Slot x) (s : Fin N → ℤ)
    (ξ : Mem ℕ) (Y : Fin N → Fin N → F) := Foam.lines s ξ (Fold.Body p q) Y

def outgoing (p : Level.Sound N x) (q : Fold.Slot x) (s : Fin N → ℤ)
    (ξ : Mem ℕ) (E : Pullback F N) (W : Chamber.Cell F N m) :=
  rows p q s ξ (W.row E) ⊔ cargo E W

theorem positive (p : Level.Sound N x) (q : Fold.Slot x) :
    0 < Ridge.finish p q := (origin p q).bound

include done₁ in
theorem terminal :
    Coffer p code.1 t₀ s ξ E V Ψ q (Ridge.late q) after₁ (D₀ (end₁-1)) B L₁ ∧
      H q.val = Chamber.card ((a,q.val),(after₁).packet) :=
  done₁.latest (positive p q) _ _ (end_beat (.self _ _))

include done₁ env in
theorem report :
    Landed x V s (Fold.top q) (Fold.hub p q) (H q.val)
      B (Zone.endAt code.1 (address code.1 p t₀ q)) (Bottom.limit p q) after₁ := by
  rw [(terminal done₁).2]
  exact landing r (terminal done₁).1 env.cal env.inc env.dye rfl

include cf
theorem final_area :
    Level.cell x W₀.level W₀.pivot = ↑body₁ := by
  have h := cf.toRim.area (E:=E)
  rw [finalArea_last] at h
  exact h

theorem final_content :
    Chamber.content x E s uid₀ W₀ = outgoing p q s ξ E W₀ := by
  change (fun c j v => (∃ i ∈ Level.cell x W₀.level W₀.pivot,
    ξ i.val = j ∧ Beam.want s c i ∧ W₀.row E i = v) ∨ cargo E W₀ c j v) = _
  rw [final_area cf]
  rfl

include env in
theorem final_pool (c : Bool) :
    #(Bundle.pool W₀.packet c) ≤ Ridge.rows p q c :=
  cf.ready.pool env.dye (by rw [final_area cf]) c

omit cf in
include done₁ in
theorem final_members :
    outgoing p q s ξ E after₁ ≤ Moor.current s uid₀ T₀ end₁ := by
  rw [← final_content (terminal done₁).1]
  exact current done₁

end NR15.Flag.Aux.Vessel
