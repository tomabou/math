import NR15.Root.MdCap

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Blank


open NR53 Matrix Finset Module Skew NR53.Branched NR53.Wedge
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Recover NR53.Phys NR53.Repair
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n k : ℕ}
  {f : Fin n → Fin n → Prop} {c d : Upper (Fin n)}
  {ρ φ : Fin n → Fin n} {χ π τ : Fin n → ℤ} {x : Binder F}
  {U : Parent F (Fin 0) n k f} {D : Fin 0 → Act F n}
local notation "emb" => Function.Embedding.refl (Fin n)


def nilBase (n : ℕ) : Base (Fin 0) n where
  axis := Fin.elim0
  area := Fin.elim0
  price := Fin.elim0
  side := fun _ => 1
  mem := fun i => i.elim0
  apart := fun i => i.elim0

def acts (F : Type) [Field F] (n : ℕ) : Fin 0 → Act F n := Fin.elim0

/-- There are no frozen pieces outside the last level. -/
def floor (F : Type) [Field F] [DecidableEq F] (f : Fin n → Fin n → Prop)
    : Parent F (Fin 0) n 0 f where
  base := nilBase n
  axis := id
  fees := fun _ => 0
  pieces := Fin.elim0
  ops := Fin.elim0
  offers := Fin.elim0
  stream := []
  origin := .real .void
  hold := .refl _ _
  floor := fun _ => 0
  bill := 0
  data := ⟨fun _ => by change (1:ℤ)%2 = 1; decide, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  pairs := fun i => i.elim0
  order := .nil
  all := by ext i; exact i.elim0
  cover := ⟨fun l β => ⟨fun h => False.elim h,fun ⟨i,_⟩ => i.elim0⟩,
    fun i => ⟨fun h => False.elim h, fun ⟨j,_⟩ => j.elim0⟩⟩
  past := .base (fun _ h => False.elim h)

theorem synced (e : Entire c) :
    Synced emb (nilBase n) (acts F n) c ρ π χ :=
  ⟨fun i => i.elim0,fun i => i.elim0,fun i h => (e i h).elim⟩

theorem entire {j : ℕ} (v : U.now c ρ π χ x j D) : Entire c := by
  intro i h
  obtain ⟨j,_⟩ := v.2.1.all i h
  exact j.elim0

theorem op :
    (floor F f).op D = LinearEquiv.refl _ _ := by
  ext
  rfl

theorem charge (v : (floor F f).now d ρ π χ x k D) :
    (floor F f).charge d π = π := by
  funext i
  have a : i ∉ d.hidden := by
    intro h
    obtain ⟨j,_⟩ := v.2.1.all i h
    exact j.elim0
  exact blend_ordinary a


end NR15.Blank
