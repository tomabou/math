import NR15.Flag.VesselAtlas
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

include env ready₁

theorem Atlas.rota :
    Ramp.Rota p q code.1 s ξ pick Q list₀ crew₀ :=
  (stocked (r₁':=r) env.stamp env.focus env.age env.cal env.inc env.dye ready₁.outside
    env.means.dims env.high ready₁.leaves env.worth env.keys ready₁.clean).rota

theorem Atlas.system (L₂ : Grid F)
    (init : Seeded a p q s V E Ψ ξ code t₀ pick z₀ Z L₂ seed) :
    Ramp.System δ p q code.1 R h S L J l s uid₀ list₀ crew₀ form₀ view
      (Inv C A r pay s V ξ code t₀ pick E Ψ q crew₀ cut z₀ Z L₂ seed J l header₀)
      (act C δ) :=
  Vessel.system env.stamp env.focus env.means env.age env.cal env.inc env.dye
    ready₁.outside env.walk env.broad env.high ready₁.leaves ready₁.size env.bound
    env.inj init env.real env.ok env.worth env.keys ready₁.clean (env.height q)

include first
theorem Atlas.make_seed :
    ∃ b, Skiff a p q₀ s V E code t₀ pick z₀ Z Y₀ Q b :=
  launched (r₁':=r) env.age env.inc env.dye ready₁.outside env.walk env.broad
    env.means.dims env.high ready₁.leaves env.worth first

include skiff
theorem Atlas.seed_core {i : Fin N} (t : i ∈ Level.cell x seed.level seed.pivot) :
    i ∈ Fold.Core p q₀ := by
  rw [skiff.source.lev,skiff.source.pin] at t
  obtain ⟨i,m₀,_⟩ := (env.worth q₀).1
  obtain ⟨hi,bi⟩ := mem_filter.mp m₀
  exact Fold.in_core.mpr (Fold.within p (Fold.in_core.mp hi) bi (Nat.le_succ _) t)

end NR15.Flag.Aux.Vessel
