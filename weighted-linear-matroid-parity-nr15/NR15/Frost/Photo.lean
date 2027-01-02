import NR15.Frost.Follow
import NR15.Bank.Read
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
variable {u₀' u₁' : Dawn.Pack F} {p₀ p₁ : Pack F}


def cache (z : Cabinet F) : Cache F := (last z,z.1.2.2)

def embed (z : Cabinet F) (g : Cache F) : Cabinet F :=
  (((z.1.1.1,z.1.1.2.1,z.1.1.2.2.1,g.1),z.1.2.1,g.2),z.2)

def reset (z : Cabinet F) : Cabinet F := embed z ((fun _ => 0),z.1.2.2)

structure Snapshot (z z' : Cabinet F) : Prop where
  zero : last z = fun _ => 0
  dims : (Repair.printed z).1 = (Repair.printed z').1
  pin : (Repair.printed z).2.1 = (Repair.printed z').2.1
  bill : z.1.1.1.2 = z'.1.1.1.2
  deep : Layered z (cache z')
  dark : ∀ i, Shade (last z' i) (z.2 i) (z'.2 i)

structure Posted (z z' : Cabinet F) : Prop extends Snapshot z z' where
  view : (Repair.printed z).2.2.1 = (Repair.printed z').2.2.1

theorem Snapshot.levels (u : Snapshot z z') (n) :
    Journal.levels n z = Journal.levels n z' := by
  unfold Journal.levels; rw [funext (fun i => (u.dark i).depth)]

theorem Snapshot.reduce (u : Snapshot z z') (a : Mem ℕ) :
    Dawn.reduce z a = Dawn.reduce z' a := by
  have h (i) : min (a i) (z.2 i).2.1 = min (a i) (z'.2 i).2.1 := by rw [(u.dark i).depth]
  rw [Dawn.reduce,Dawn.reduce,u.dims,funext h]

theorem post (u : Guard z z' c₀) (g : last z = fun _ => 0) :
    Posted (unturn z t e) (embed (unturn z' t e) c₀) := by
  have eq : (unturn z t e).1 = (unturn z' t e).1 := by
    simp only [unturn,prices,Repair.printed,u.pair.front]
  exact ⟨⟨g,congrArg (fun p => p.1.1.1.1) eq,congrArg (fun p => p.1.1.1.2.1) eq,
    congrArg (fun p => p.1.1.2) eq,u.layered,u.pair.dark⟩,congrArg (fun p => p.1.1.1.2.2.1) eq⟩


end NR15.Frost
