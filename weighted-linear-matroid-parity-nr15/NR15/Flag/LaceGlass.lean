import NR15.Flag.CrossArm
import NR15.Flag.BeamFlood
import NR15.Flag.LaceCriteria
/-! Physical hub requests and old side arms cover exactly the
non-chosen inputs of the heavy revision. -/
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
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)


open Bundle NR15.Root.Flag
variable {J : Relay.Solver F}
    {addr : Cells d → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {n : ℕ} {X : Packet} {V : Roster.Sheet F} {μ : Mem ℕ} {A₀ : TagTree.Array}
    (c : Core J d u addr K₀ tag n X V μ A₀)


open NR15.Flag.Numerical

namespace Core.View
variable {D₁ : Mem (Sluice.Entry F)}
    {uid : Fin N → ℕ} {J₀ : ℕ → Fin N} {o n₀ t : ℕ}
    {X₀ Y₀ : ℕ → Beam.Surface F N} {z₀ : Lace.Source F}
    {Ψ : ℕ → Lace.Dual F N} {j₁ K₁ r₁ : ℕ}
    (y₀ : Lace.View s uid n₀ D₁ (Beam.fill Y₀ (X₀ n₀) n₀) J₀ o K₁ r₁ z₀ Ψ)
    (series : Beam.Series s uid n₀ D₁ X₀ Y₀ J₀)
    (h₀ : Lace.sub o z₀ t)
    (test : j₁ ∈ Tile.names (Sluice.cols z₀.1.1))
variable {W : Fin N → Fin N → F}
    {C : ∀ b, Fin (d b).n → Fin N → F} {E : Pullback F N}
    {t₀ : ℤ}
local notation "φ" => Beam.probe s (Prod.fst (Prod.snd (Prod.fst z₀))) (Ψ j₁)
local notation "prepared₀" => (Lace.setup (Lace.page z₀) j₁)
local notation "pin₀" => (Prod.fst (Prod.snd (Prod.snd (D₁ t))))
local notation "c₀" => (Prod.fst (Prod.snd (Prod.fst z₀)))
local notation "source₀" => (Sluice.old (Prod.fst (Prod.fst z₀)) j₁)
local notation "hub₀" => (R.hub k)

include r y₀ series h₀ test
theorem expose
    (phase : Y₀ t = Flood.beforeAt x E g hub₀ W t₀)
    (pivot : J₀ t = hub₀) (p : pin₀ ∉ Tile.names z₀.2.1)
    (hubs : ∀ b : ChildrenAt z k,
      Beam.want s c₀ (z.hubs.hub b.val) →
      Lace.Alias uid D₁ J₀ X₀ o z₀ t (addr (hubCell d b)) (z.hubs.hub b.val))
    (arms : ∀ b : ChildrenAt z k, b ≠ u → ∀ i : Fin (d b).n,
      c₀ = false ∨ (d b).tint i = 1 →
      Lace.clear D₁ o z₀ (addr (armCell d b i)) ∧
      source₀ (addr (armCell d b i)) = φ (E (g+1) (C b i))) :
    fixedPieces d u addr pin₀ c₀ (Flood.inputs d W C) (W hub₀) (E (g+1)) φ prepared₀ := by
  constructor
  · rw [y₀.gauge series test h₀ p,phase,pivot];rfl
  rintro ⟨b,_|i⟩ q w
  · have e : Beam.want s c₀ (z.hubs.hub b.val) := w.imp_right of_decide_eq_true
    have l : z.hubs.hub b.val ∈ (Y₀ t).dom := by
      rw [phase]
      apply (r.calendar.slice.agrees r.positive.le).mpr
      rw [← z.belongs,z.hubs.own]
      exact b.prop
    have a := y₀.read_alias series test h₀ (hubs b e) l e
    rw [phase] at a
    exact a
  have e : b ≠ u := by
    rintro rfl
    exact q (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  obtain ⟨f,h⟩ := arms b e i (w.imp_right of_decide_eq_true)
  exact (y₀.passive f).trans h

end Core.View
end NR15.Flag.Aux
