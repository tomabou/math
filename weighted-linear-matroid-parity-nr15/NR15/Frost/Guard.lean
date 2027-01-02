import NR15.Frost.Cache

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
variable {T : ι → ℝ} {f₀ : ι → Mem Bool} {c₀ c₁ : Cache F} {t₀ : ℝ}

def Layered (z : Cabinet F) (c : Cache F) :=
  ∀ (n : ℕ), (Repair.printed z).1.1 = n → Frozen (Repair.printed z).1.2
    (piles n z) (currentPin n z) (fun i => c.1 i.val) c.2

structure Guard (z z' : Cabinet F) (c : Cache F) : Prop where
  pair : Parallel c.1 z z'
  layered : Layered z c

theorem Parallel.valid (a : Parallel d₀ z z') (u : Tide.Valid z f) : Tide.Valid z' f := by
  constructor
  · rw [← a.front]
    exact u.safe
  · rw [← a.arm]
    exact u.closed
  rw [← a.front,← a.arm]
  exact u.silent

theorem Parallel.climb_price (a : Parallel d₀ z z') (v : Tide.Valid z f)
    (g : (Tide.price z f : ℝ) ≤ t₀) : Tide.Costs z'.1 f t₀ := by
  rw [← a.front];exact v.safe.costs g

theorem Parallel.reduce (a : Parallel d₀ z z') (m : Mem ℕ) :
    Dawn.reduce z m = Dawn.reduce z' m := by
  have e : (Repair.printed z).1.1 = (Repair.printed z').1.1 := by
    unfold Repair.printed;rw [a.front]
  have h (i) : min (m i) (z.2 i).2.1 = min (m i) (z'.2 i).2.1 := by rw [(a.dark i).depth]
  rw [Dawn.reduce,Dawn.reduce,e,funext h]

theorem Guard.invoice (a : Guard z z' c₀) (f : Mem Bool) :
    cost (Front.climb z',c₀) ≤ Dawn.fee z f := by
  have e := a.pair.climb_same.due (v:=c₀.2)
  exact e.ge.trans (Frost.invoice _ c₀.1 _ f)


end NR15.Frost
