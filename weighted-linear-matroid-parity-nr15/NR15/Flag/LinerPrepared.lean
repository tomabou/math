import NR15.Flag.LinerMatch
import NR15.Flag.VesselRefresh
import NR15.Flag.LinerRate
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

variable {U₀ : Mix.Reg F N}
    (res : Reserve p q s ξ code.1 R S t₀ Y₀ U₀ P M₀)
local notation "rate₁" => (Liner.rate (Prod.fst code) R h S p q)
local notation "cells₁" => (Ridge.rows p q false)

include env ready₁ first skiff
theorem Atlas.enclose :
    Level.cell x seed.level seed.pivot ⊆ ↑(Fold.Body p q) := by
  intro i y
  exact first.sub.2.2 (Fold.shrink _ _ (env.seed_core ready₁ first skiff y))

include res
theorem Atlas.prepared :
    Liner.Ready arg₁ rate₁ := by
  have z := env.means
  have t : 1 ≤ (rate₁:ℝ) := by exact_mod_cast Liner.unit (q:=q) z
  have u := env.enclose ready₁ first skiff
  have h₁ := skiff.ready.pool env.dye u
  have a : ∀ c, (Mix.get M₀ c).1 ≤ S*Cloth.width code.1 R c :=
    fun c => (Nat.le_add_right _ _).trans (res.room c)
  have a' := res.room_more (seed:=seed) z.dark (fun c => (h₁ c).trans (by omega))
  have b : ∀ c, (Mix.get table₁ c).1 ≤ 2*Ridge.rows p q c := by
    intro c; rw [Ramp.Pocket.arm]
    exact (h₁ c).trans (by omega)
  constructor
  · rw [env.request first skiff]
    exact ⟨t,fun c => Nat.cast_le.mpr (Liner.seen (q:=q) z a c),
      fun c => Nat.cast_le.mpr (Liner.here z b c),
      fun c => Nat.cast_le.mpr (Liner.area z a b c),
      fun c => Nat.cast_le.mpr (Liner.opposite z a' b c),Nat.cast_le.mpr (Liner.capped (q:=q) z),
      Nat.cast_le.mpr (Liner.trials (q₀:=q₀) z b)⟩
  · apply Nat.cast_le.mpr
    change Sail.count (Ridge.index x,q.val) ≤ _
    have e : Sail.count (Ridge.index x,q.val) = pos p q+1 := index_len p q
    rw [e]
    exact Liner.count_rows z ((slot_rows p q false).trans (Nat.mul_le_mul_right _ (by decide)))
  · rw [env.packet first skiff]
    exact Nat.cast_le.mpr (Liner.count_rows z ((skiff.ready.size u).trans
      (Nat.le_mul_of_pos_left _ (by decide))))
  · have plan := stocked (r₁':=r) env.stamp env.focus env.age env.cal env.inc env.dye ready₁.outside
      env.means.dims env.high ready₁.leaves env.worth env.keys ready₁.clean
    refine ⟨cells₁,plan.sized,?_⟩
    have e : (Liner.survey arg₁).2.1 = Ridge.finish p q := Sail.last
    rw [e,← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_mul]
    apply Nat.cast_le.mpr
    have y := env.height q
    have hh := rows_pos p q false
    apply Liner.piece z
    refine (Nat.mul_le_mul (show Ridge.finish p q ≤ S*h by omega)
      (show cells₁+1 ≤ 2*cells₁ by omega)).trans ?_
    rw [show S*h*(2*cells₁) = 2*(S*h*cells₁) by ring]
    exact Nat.mul_le_mul_right _ (by decide)

end NR15.Flag.Aux.Vessel
