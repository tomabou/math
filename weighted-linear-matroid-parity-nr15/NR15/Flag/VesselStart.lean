import NR15.Flag.VesselEquipped
import NR15.Flag.VesselCopies
import NR15.Flag.VesselAttend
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

include env ready₁

theorem Atlas.attends (g : Beat p q q₁ d i) (x : crew₀ i c j v) :
    P c j v ∧ (c = false → Torch.Hears p Ψ q₁ d L₀ j v) :=
  Vessel.attend (r₁':=r) env.stamp env.focus g env.age env.cal env.inc env.dye ready₁.outside
    env.walk env.broad env.means.dims env.high ready₁.leaves env.worth
    ready₁.clean ready₁.welcome x

theorem Atlas.columns (b : o+t ≤ finish p q) : Ramp.Rack.scope crew₀ o t ≤ P := by
  rintro c j v ⟨i,h,y⟩
  exact (env.attends ready₁ (actual (show o+i < finish p q by omega)) y).1

include skiff clear
theorem Atlas.future : Future p q 0 Ψ crew₀ tests₁ := by
  intro i _ r d t j v e
  obtain ⟨c,w⟩ := env.attends ready₁ t e
  intro r₀ d₀ h
  rw [tests_quiet skiff clear c]
  exact w rfl _ _ h

include first
theorem Atlas.hears :
    ∀ i v, Chamber.content x E s uid₀ seed false i v →
      Torch.Hears p Ψ q₀ false tests₁ i v := by
  rintro i v (⟨j,m,rfl,w,rfl⟩ | h)
  · change Torch.Hears p Ψ q₀ false tests₁ (ξ j.val) (seed.row E j)
    rw [physical_row skiff m]
    intro r₀ d₀ t
    rw [tests_quiet skiff clear (ready₁.welcome.columns j false w)]
    exact ready₁.welcome.trials _ first.sub false j (env.seed_core ready₁ first skiff m) _ _ t
  exact first_hears (r₁':=r) env.inc env.dye env.walk env.worth ready₁.clean
    first skiff ready₁.welcome h

theorem Atlas.started :
    Position C A r pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z tests₁ seed J l 0
      (fun _ => new₁) stand₁ (fun _ => seed) z₀ Z tests₁ (startup F seed.packet) :=
  opened env.dye (env.rota ready₁).linked env.walk env.worth first skiff
    (env.hears ready₁ first skiff clear) (env.future ready₁ skiff clear)

theorem Atlas.execution :
    Ramp.System δ p q code.1 R h S L J l s uid₀ list₀ crew₀ form₀ view inv₁ (act C δ) :=
  env.system ready₁ tests₁ (seeded first skiff (env.hears ready₁ first skiff clear))

end NR15.Flag.Aux.Vessel
