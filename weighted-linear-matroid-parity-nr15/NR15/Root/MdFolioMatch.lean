import NR15.Root.MdFolioLead
import NR15.Root.MdFolioStretch
import NR15.Roll.Matched
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

open NR15.Root.Court NR15.Root.Tidy NR15.Root.Thin
variable {S₁ : Set I} {y : Ext F (Fin n → F)}

open NR53.Recovery.Mid.Fir.Fast NR53.Substitute NR53.Substitute.Pool
variable {solver : NR53.Recovery.Book.Solver F} {C : ℕ}

open NR53.Wedge.Spin.Deferred.Circuit
open NR53.Elim
variable {pin : Fin n → Fin n}
local notation "χ₀" => signs g.bits

open NR53.Repair.Actual.Retie

open NR53.Wedge.Spin.Deferred.Nested.Returning
variable {x' y' : Grid F} {q₀ : ℕ}
attribute [local instance] nonempty_world

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {k₁ m₂ : ℕ}
  {R₁ : Parent F I₀ n k₁ rel₁} {D₂ : I₀ → Act F n} {book₀ : Binder F}
  {moved : Upper (Fin n)} {leg : Branched.Layout p S n}
  {η : Fin n → ℤ} {echo : Flip.Board F} {z : Part F n}

open NR53.Branched.Reduce
open NR15.Tier.Track
variable {gate gate₀ : Set (Fin n) → Prop} {Λ Ξ : Set (Fin n)}

variable {r₀ k₂ : ℕ}


open NR15.Shuttle
variable (hot : Stowed g N H a b M₀)
  (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
include hot st

theorem Stowed.panel (j : 5 * lights g.bits + j₀ + 1 ≤ H*H) :
    NR15.Shuttle.Panel (g.desk log) n (H*H) j₀ := by
  have y := hot.closing (f:=g) (stub:=(fun _ => 0,g.chart)) (mask:=fun _ => false) st
  refine ⟨I,inferInstance,P₀.base,D,j₀,g.bits,g.medium,y,?_,?_⟩
  · rw [tally_lights]
    have u := hot.groups st
    omega
  intro i
  rw [← Set.fintypeCard_eq_ncard,← (st.2.2.log.localData i).matrix.names.count]
  exact st.2.2.log.span i

def Shaded (g : Part F n) (M : ℕ) :=
  ∀ i ∈ g.shape.hidden, ((range g.chart.1).filter (fun k => i ∈ Old.area n g.chart k)).card ≤ M*M

variable (cold : Reserve P₀ base stub N H a b M₀ f active flags)
  (claim : Claim P₀ D base g f mask Δ)
  (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
include cold claim ans

set_option quotPrecheck false
local notation "x₀" => dossier n g.z f.z log stub mask
local notation "call₀" => Returning.launch N H a b M₀ (x₀) g.piles f.piles f.cuts f.index
local notation "raw₀" => (x₀).raw.plan.1
local notation "probe₀" => ((x₀).probes g.piles f.piles).1


set_option maxHeartbeats 1400000 in
theorem Shown.probed (j : 5 * lights g.bits + j₀ + 1 ≤ H*H) (d : Shaded g M₀) :
    Returning.Ready N H a b M₀ j₀ (call₀) ∧
    Returning.close (call₀) = extendBy f g log (raw₀) (probe₀) := by
  have v := claim.rules cold.toCold st hot
  have k := Stowed.ready cold.ready
  have t := cold.ready.tray
  have h := ans.plans cold hot claim
  have p : raw₀ ≤ H*H := by omega
  have t₁ := cold.ready.tray
  rw [cold.price] at t₁
  have y := (Returning.matched (b:=x₀) v t.bound.sound.width hot.checked k.checked
    hot.data.1 k.data.1 (listed P₀) P₀.data cold.frozen k.steps
    t₁ d cold.toCold.cover h.1 p (hot.panel st j)).1
  refine ⟨y,?_⟩
  have z₁ := Returning.described (b:=x₀) v t.bound.sound.width hot.checked k.checked hot.data.1 k.data.1
  have u := Returning.grouped (raw₀) (Returning.keys (x₀).notice (x₀).raw.plan)
  unfold extendBy
  rw [k.steps]
  have w := t.bound.sound.width
  change (x₀).width = n at w
  let R := Returning.reps (raw₀) (Returning.keys (x₀).notice (x₀).raw.plan)
  let G := Pull.before (x₀).desk (raw₀) (probe₀)
  change Returning.expose (raw₀) (x₀).width R G
    (Shell.transform (x₀).width N H a (b+1) M₀ (raw₀) f.chart f.cuts f.index f.lit
      (Returning.insert (raw₀) (x₀).width R G)) = _
  rw [w]
  exact z₁.complete u v.close (listed P₀) t.permit t.room.hinge h.1 p

end NR15.Root.Cargo
