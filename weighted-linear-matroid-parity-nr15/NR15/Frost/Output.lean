import NR15.Frost.Revive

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

theorem Alike.face (a : Alike d₀ m₀ m₁) :
    faces m₀ = faces m₁ := by
  have e (i) : fromPin m₀.1.1.1.1 m₀.2 i = fromPin m₁.1.1.1.1 m₁.2 i := by
    rw [fromPin,fromPin,a.entry,a.flag,(a.dark i).head]
  unfold faces
  rw [funext e,a.entry]
theorem Alike.profile (a : Alike d₀ m₀ m₁) : Loom.profile m₀ = Loom.profile m₁ := by
  unfold Loom.profile
  rw [a.entry,a.face]
theorem Alike.row (a : Alike d₀ m₀ m₁) (u : Mem F) :
    undoRow m₀.1.1.1.1 m₀.2 u = undoRow m₁.1.1.1.1 m₁.2 u := by
  funext i
  rw [undoRow,undoRow,a.entry,a.undo_row]

theorem portion (w : Look A z P) (e : Frozen b₀ (crest w).pole (crest w).pin ρ₀ v)
    (a : Alike d₀ mˣ m₁) :
    rectangle (rank x₁) (size x₁) (retrieve (renewed x₁)) =
      (hopBack z).1.1.1.1.2.2.1 := by
  have d : rank x₁ = b₀ := by simp only [rank,← a.entry];rfl
  have n₀ : size x₁ = n := by simp only [size,← a.entry]; exact w.mid.data.length
  change _ = rectangle b₀ (mˣ.1.1.1.1.1.1) (undoAt mˣ.1.1.1.1 mˣ.2)
  rw [d,n₀,w.mid.data.length]
  funext i j
  by_cases h : i < b₀
  · by_cases g : j < n
    · rw [rectangle_in _ h g,rectangle_in _ h g]
      exact revive w e a ⟨i,h.trans_le w.mid.data.bound⟩ ⟨j,g⟩ h
    simp only [rectangle,tab_in _ _ h,tab_out _ _ (le_of_not_gt g)]
  simp only [rectangle,tab_out _ _ (le_of_not_gt h)]


end NR15.Frost
