import NR15.Flag.VesselClear
import NR15.Flag.VesselPaid
import NR15.Flag.RampComplete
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
local notation "work₁" => (Ramp.complete δ view (act C δ))
local notation "cut₁" => (Ramp.toll δ (Prod.fst code) R h S L p q (Ramp.law D₀) 0 t length₁)
local notation "full₁" => (Ramp.price δ (Prod.fst code) R h S L p q)
local notation "depth₁" => (logFactor (S*h)+1)
local notation "request₁" => (((t,length₁,cover₁),x₀) : Task F)

theorem paid_whole (C : Relay.Solver F) (h : 0 < δ) :
    Bill F (Ramp.complete δ view (act C δ)) :=
  Ramp.paid_complete h wired (paid_act C h)

include env ready₁ first skiff clear valid index₀ old init₁
theorem Atlas.finish_run (start : inv₁ t T₀ D₀ x₀) :
    ∃ T₁ D₁ x₁, inv₁ end₁ T₁ D₁ x₁ ∧
      T₁ 0 = new₁ ∧
      Ramp.Preserve t T₀ T₁ D₀ D₁ (view x₀).2.1 (view x₁).2.1 ∧
      work₁ request₁ x₁ (cut₁ + full₁ (Ramp.law D₁) depth₁ t length₁) := by
  have m := env.execution ready₁ first skiff clear
  have k := Nat.add_sub_of_le (m.read start).course.before
  have b : length₁ ≤ 2^depth₁ := by
    have f : S*h+2 < 2^depth₁ := Nat.lt_pow_succ_log_self (by decide : 1<2) _
    have r := env.height q
    omega
  have a₁ := env.active ready₁ first skiff clear index₀ valid old init₁
  obtain ⟨T₁,D₁,x₁,w₁,h₁,z₁⟩ := m.close start b k.le (by rw [k]; exact a₁)
  rw [k] at w₁
  exact ⟨T₁,D₁,x₁,w₁,(h₁.stage 0 (Nat.zero_le _)).symm.trans init₁,h₁,z₁⟩

end NR15.Flag.Aux.Vessel
