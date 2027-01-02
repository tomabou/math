import NR15.Slope.Rows

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Slope

open NR53 NR53.Wedge NR53.Front NR53.Phys NR53.Repair NR53.Repair.Actual.Middle
open NR15.Run Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H k d t R o i₀ j₀ : ℕ}
  {i j l : Fin n} {p : Mouth.Scale} {a a₀ a₁ : Bank.Old F n} {χ : Fin n → Bool}
  {g g' u : Fin n → Fin n} {S E : Set (Fin n)} {f m : Mem Bool} {w : Mem ℕ}
  {z z₀ : Pencil F} {x : Cabinet F} {A : Grid F}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {v : Actual.Middle.Layer F n} {ι : Type*} {T : ι → ℝ}
  {root : Fin n → Fin n} {V : ℕ → Fin n → F}
  {Y U : Set (Fin n)} {j₁ : ℕ}

abbrev Panel (F : Type) := Pencil F × Mem ℕ × Grid F
def stage (y : Panel F) (i H : ℕ) : Panel F :=
  (openAt y.1 i,slots y.1 i y.2.1,records y.1 y.2.2 i (y.2.1 i) H)

structure Screen (χ : Fin n → Bool) (a : Bank.Old F n) (y : Panel F) : Prop where
  board : Shows χ a y.1
  uniform : Bank.Same a.owner a.slots
  count : ∀ i, y.2.1 i.val = a.slots i
  full : ∀ i k, y.2.2 i.val k = a.rows k i

variable {y : Panel F}

def advance (r₀ : Roots root a.owner χ a.price a.pile a.matrix M) (y : Panel F)
    (i : Fin n) (H : ℕ) : Bank.Old F n where
  owner := (exposed r₀ i).child
  price := (exposed r₀ i).price
  pile := under a χ i
  matrix := transport (exposed r₀ i).change a.matrix
  slots j := (stage y i.val H).2.1 j.val
  rows k j := (stage y i.val H).2.2 j.val k

variable (r₀ : Roots root a.owner χ a.price a.pile a.matrix M)
  (q : Screen χ a y)

include q

theorem step_slot (i j : Fin n) (H : ℕ) :
    (advance r₀ y i H).slots j =
      if j ∈ Bank.area (exposed r₀ i) then a.slots j+1 else a.slots j := by
  change slots y.1 i.val y.2.1 j.val = _
  rw [slots,q.board.width,tab_in _ _ j.isLt,q.count]
  simp only [flagged r₀ q.board i j]
  split
  next h => exact (ite_eq_left (show j ∈ Bank.area (exposed r₀ i) from h)).symm
  next h => exact (ite_eq_right (show j ∉ Bank.area (exposed r₀ i) from h)).symm

theorem step_new {i : Fin n} (w : a.slots i < H) (j : Fin n) (v : j ∈ Bank.area (exposed r₀ i)) :
    (advance r₀ y i H).rows (a.slots i) j = (exposed r₀ i).source j := by
  have v₁ := (flagged r₀ q.board i j).mpr v
  change records y.1 y.2.2 i.val (y.2.1 i.val) H j.val (a.slots i) = _
  rw [changed q.board.width v₁ w,q.count,source_value,ite_eq_left (show 0 < _ from v)]
  unfold entry
  dsimp only
  rw [ite_eq_left rfl,q.board.pin,weights r₀ q.board i]
  rfl

theorem step_old {i : Fin n} (w : a.slots i < H) (h : 0 < (a.pile (a.owner i)).1)
    (k : ℕ) (j : Fin n) (v : k < a.slots j) :
    (advance r₀ y i H).rows k j = Bank.Signals (exposed r₀ i).change a.rows k j := by
  change records y.1 y.2.2 i.val (y.2.1 i.val) H j.val k = _
  rw [Bank.Signals,Actual.Middle.Layer.apply]
  by_cases l : (page y.1 i.val).1 j.val
  · have u := (flagged r₀ q.board i j).mp l
    have m := domain r₀ i h
    have c := q.uniform j i (show j ∈ cell a i from m ▸ (show j ∈ Bank.area (exposed r₀ i) from u))
    rw [changed q.board.width l (by omega),q.count]
    unfold entry
    dsimp only
    rw [ite_eq_right (by omega),q.board.pin,weights r₀ q.board i,q.full,q.full]
    rfl
  have k₀ : (exposed r₀ i).scalar j = 0 := by
    by_contra m
    exact l ((flagged r₀ q.board i j).mpr ((exposed r₀ i).allowed j m).2.2)
  rw [same l,q.full,k₀,zero_mul,add_zero]

end NR15.Slope
