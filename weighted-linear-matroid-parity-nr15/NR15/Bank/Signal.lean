import NR15.Bank.Shelf

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bank

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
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

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}
open NR15.Crown NR15.Handoff
variable {S E : Set (Fin n)} {g g' : Fin n → Fin n}
  {ξ η : ℕ → Fin n → F} {m₀ : Mem ℕ}

variable {V W : ℕ → Fin n → F} {w₀ : Add r δ μ o ξ η}


theorem compose (D G : Matrix (Fin n) (Fin n) F) (V : ℕ → Fin n → F) :
    Signals G (Signals D V) = Signals (G*D) V := by
  funext k
  exact mulVec_mulVec .. 

theorem Reads.sample (w₀ : Add r δ μ o ξ η) (v₀ : Reads μ η D V) (l : Internal r.child D)
    (e : i ∈ area r) : V o i = (D *ᵥ r.source) i := by
  rw [v₀ o i (by rw [w₀.at_slot e];omega)]
  exact lift_read l fun j y => w₀.new _ ((area_child r _ _ y).mp e)

theorem Reads.zero (l : Internal r.child D)
    (e : i ∉ area r) : (D *ᵥ r.source) i = 0 := by
  by_contra h
  obtain ⟨j,k,v⟩ := vec_trace h
  exact e ((area_child r _ _ (l i j k)).mpr (Middle.Layer.supports v).1)

theorem Reads.ascend (w₀ : Add r δ μ o ξ η) (v₀ : Reads μ η D V)
    (l : Internal r.child D) (g₀ : Internal r.top G) :
    Reads δ ξ (G*D*r.change) (Signals G V) := by
  intro k i t
  rw [← compose r.change (G*D),← compose D G]
  refine lift_read g₀ ?_
  intro j y
  have h := t.trans_eq (w₀.same i j y)
  rw [v₀ k j (h.trans_le (w₀.grow _))]
  exact lift_read l fun a q => w₀.old _ _ (h.trans_eq (w₀.same _ _ (r.sub j a q)))


end NR15.Bank
