import NR53.WispExact

/-! Two-way membership and exact sizes of duplicate-free output lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}

variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}

open Reserve.Strand

variable {d : Reserve.Shelf} {A : Finset (Fin n)}

theorem ListsAxes.hit_iff (h : ListsAxes d A) (k : ℕ) :
    hit d k ↔ ∃ i ∈ A, i.val = k := by
  change Reserve.occurs d.1 k ↔ _
  rw [Cue.occurs_iff,h.2,axes,mem_image]

theorem ListsAxes.has (h : ListsAxes d A) (i : Fin n) :
    hit d i.val ↔ i ∈ A := by
  rw [h.hit_iff]
  simp only [Fin.val_inj,exists_eq_right]

theorem ListsAxes.bit (h : ListsAxes d A) (i : Fin n) : d.2 i.val = true ↔ i ∈ A :=
  (h.1.2 _).trans (h.has i)

theorem ListsAxes.length (h : ListsAxes d A) : d.1.1 = A.card := by
  have e : Set.InjOn d.1.2 (range d.1.1) :=
    fun i a j b v => h.1.1 i (mem_range.mp a) j (mem_range.mp b) v
  have t := congrArg Finset.card h.2
  rw [Log.Renew.ids,axes,card_image_of_injOn e,card_range,
    card_image_of_injective _ Fin.val_injective] at t
  exact t

end NR53.Front.Look.ScanEnv
