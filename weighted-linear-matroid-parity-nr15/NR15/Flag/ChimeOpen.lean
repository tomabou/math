import NR15.Flag.ChimeDossier
import NR15.Flag.ChimeMake
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ p : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt Lens
variable [NeZero n] {ψ : Fin n → Bool} {w : Set (Fin n) → Bool → Prop}
  {a : ℕ} {r₀ : Option ℕ} {h : Shelf F} {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {α β : Spin.Structure (Fin n)} {l₀ : ℤ}

open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
variable {V : Type} [Fintype V] [DecidableEq V] {rel : Fin n → Fin n → Prop}
    {P : Parent F V n o rel} {start : V → ℕ} {rates : ℕ → ℕ} {entries : V → Act F n}
    {g u v : Part F n} {j₀ : V}
local notation "emb" => Function.Embedding.refl (Fin n)

open NR53.Wedge.Recover Agenda
variable {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {log : Binder F} {mask : Mem Bool} {Δ : Finset (Fin n)}
  {X₀ X₁ : Grid F} {Y : List (Fin n)} {t M₀ : ℕ}
local notation "book" => dossier n g.z u.z log stub mask

variable (ans : Shown P entries t g u v start log stub mask Δ X₀ X₁ Y)
  (hot : Stowed g N H a b M) (cold : NR15.Root.Cargo.Reserve P start stub N H a b M₀ u active flags)
  (st : P.now g.shape g.owner g.fees (signs g.bits) log t entries)
local notation "out" => rightTime g u v log stub mask

include ans hot cold st

theorem pop_timed : Timed P start u g entries (out) := by
  refine ⟨cold.sites,st.2.1,cold.tone.symm,hot.ok.tape.clean.build.separate,?_,?_⟩
  · intro k e a₁
    obtain ⟨j,l,h₀⟩ := cold.sites.seen k e
    rcases h₀.eq_or_lt with h₀|h₀
    · exact (a₁ ⟨j,h₀.symm⟩).elim
    exact regular ans l h₀
  exact refreshed_at ans hot cold st

theorem pop : Link N H u g v (credit P start u N H) := by
  have e₀ : v.shape.hidden ⊆ g.shape.hidden := by
    intro i y
    have r₁ := (cold.covers.part i).mpr ((ans.covered.part i).mp y)
    exact (st.2.1.hidden i).mpr ((cold.zone i).mp (u.shape.hidden_subset r₁))
  refine (pop_timed ans hot cold st).build cold ans.covered
    ans.built.tape.clean.build.separate (fun _ _ y => y.positive hot.ok.tape.clean.build)
    ?_ (opening ans hot cold)
  intro l α y i t₀
  rw [cold.owner]
  refine after_size ans.change y t₀ ?_
  intro j e
  rw [ans.col,twist,twist,blend_hidden (e₀ (y.below e)),cold.tone]
  rfl

end NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
