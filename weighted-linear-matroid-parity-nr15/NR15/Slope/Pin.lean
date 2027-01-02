import NR15.Slope.Choose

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

/-- A single old head receives its exact duration as allowance. -/
def fund (z : Pencil F) (i : ℕ) : Pencil F :=
  (z.1,store (fun _ => 0) (z.pin i) (z.stack (z.pin i)).1,z.2.2)
def side (z : Pencil F) (i : ℕ) := decide (z.pin i < z.dims.2)
def coins (a : Bank.Old F n) (i j : Fin n) :=
  if j = a.owner i then (a.pile (a.owner i)).1 else 0

def time (z : Pencil F) (i : ℕ) := (z.stack (z.pin i)).1
def page (z : Pencil F) (i : ℕ) : Bank.Page :=
  (tab false z.dims.1 ((fund z i).flag (side z i)),time z i,z.segment)

def openAt (z : Pencil F) (i : ℕ) := (fund z i).take (side z i) 0

namespace Shows
variable (s₀ : Shows χ a z)
include s₀

theorem pile (i : Fin n) : z.stack i.val = a.pile i := congrFun s₀.stack i

theorem load (i : Fin n) :
    Pencil.LoadedAt (fund z i.val) a.owner χ a.price a.pile (coins a i) := by
  refine ⟨s₀.width,s₀.side,s₀.pin,s₀.price,s₀.stack,?_⟩
  funext j
  change store (fun _ => 0) (z.pin i.val) (z.stack (z.pin i.val)).1 j.val = _
  simp [store,s₀.pin,s₀.pile,coins,Fin.val_inj]

theorem color (i : Fin n) : Slope.side z i.val = χ (a.owner i) := by rw [Slope.side,s₀.pin,s₀.side]

theorem cost (i : Fin n) : time z i.val = (a.pile (a.owner i)).1 := by
  rw [time,s₀.pin,s₀.pile]

end Shows

variable (r₀ : Roots root a.owner χ a.price a.pile a.matrix M)
def exposed (r₀ : Roots root a.owner χ a.price a.pile a.matrix M) (i : Fin n) :=
  nextLayer r₀ (χ (a.owner i)) (coins a i)
theorem hours (i j : Fin n) (e : 0 < (a.pile (a.owner i)).1) :
    (exposed r₀ i).hours j =
      if j ∈ cell a i then (a.pile (a.owner i)).1 else 0 := by
  change dropTime (scheduled a.pile χ (χ (a.owner i)) (coins a i)) a.pile a.owner j = _
  rw [dropTime,r₀.top_size j]
  by_cases w : a.owner j = a.owner i
  · simp [scheduled,coins,w,e,cell,bundle]
  simp [scheduled,coins,w,cell,bundle]

theorem domain (i : Fin n) (e : 0 < (a.pile (a.owner i)).1) :
    Bank.area (exposed r₀ i) = cell a i := by
  ext j
  change 0 < (exposed r₀ i).hours j ↔ _
  rw [hours r₀ i j e]
  split <;> first | exact iff_of_true e (by assumption) | exact iff_of_false (lt_irrefl _) (by assumption)


end NR15.Slope
