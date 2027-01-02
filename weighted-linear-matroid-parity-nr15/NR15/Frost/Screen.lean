import NR15.Frost.Output
import NR15.Frost.Write
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}

set_option quotPrecheck false
local notation "mˣ" => Front.climb z
local notation "x₀" => ((Front.climb z,d₀,v) : RowBook F)
local notation "b₀" => (Repair.printed z).1.2
local notation "ρ₀" => (fun i : Fin n => d₀ i.val)

local notation "x₁" => ((m₁,d₀,v) : RowBook F)
open NR15.Loom

theorem front (w : Look A z P) (e : Frozen b₀ (crest w).pole (crest w).pin ρ₀ v)
    (a : Alike d₀ mˣ m₁) :
    (copy (renewed x₁)).1 = (hopBack z).1 := by
  have h : replaced (renewed x₁) = (hopBack z).1.1.1.1.2.2.1 := portion w e a
  have p : (restoreAll m₁).1.1.1.1.2.1 = (hopBack z).1.1.1.1.2.1 := a.face.symm
  change (putMatrix (restoreAll m₁) (replaced (renewed x₁))).1 = _
  rw [h]
  refine Prod.ext (Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext p (Prod.ext rfl ?_))) ?_) ?_)
    (Prod.ext ?_ ?_)
  · exact congrArg (fun u => u.1.1.1.1) a.entry.symm
  · change tab (0:F) m₁.1.1.1.1.1.1 (undoRow m₁.1.1.1.1 m₁.2 m₁.1.1.1.1.2.2.2) =
      tab _ mˣ.1.1.1.1.1.1 (undoRow mˣ.1.1.1.1 mˣ.2 mˣ.1.1.1.1.2.2.2)
    rw [a.row,a.entry]
  · exact congrArg (fun u => u.1.1.2) a.entry.symm
  · exact congrArg (fun u => u.1.2) a.entry.symm
  · exact congrArg (fun u => u.2.1) a.entry.symm
  · change rectangle m₁.1.2.1 m₁.1.1.1.1.1.1 (fun i => undoRow m₁.1.1.1.1 m₁.2 (m₁.1.2.2 i)) =
      rectangle mˣ.1.2.1 mˣ.1.1.1.1.1.1 (fun i => undoRow mˣ.1.1.1.1 mˣ.2 (mˣ.1.2.2 i))
    simp only [a.row]
    rw [a.entry]

variable {t₀ : ℝ}

theorem read_clear (w : Look A z P) (e : Frozen b₀ (crest w).pole (crest w).pin ρ₀ v)
    (a : Alike d₀ mˣ m₁) (u : Tide.Safe (hopBack z).1.1.1.1 f)
    (k : (Tide.price (hopBack z) f : ℝ) ≤ t₀) :
    Tide.Costs (restoreAll m₁).1 f t₀ ∧
    rare (page (Loom.profile m₁) f) (retrieve (renewed x₁)) := by
  have h := u.costs k
  rw [← front w e a] at h
  refine ⟨⟨⟨⟨h.bound.width,h.bound.labels,h.bound.keep⟩,h.bound.due⟩,h.depth,h.work⟩,?_⟩
  intro i y j m x
  have t := u.sparse
  change Tide.clear (hopBack z).1.1.1.1 f at t
  rw [← front w e a] at t
  have q := t i y j m x
  exact (rectangle_in (retrieve (renewed x₁)) y m).symm.trans q


end NR15.Frost
