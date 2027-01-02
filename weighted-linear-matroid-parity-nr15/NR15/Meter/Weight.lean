import NR15.Slope.Release

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Meter

open NR53 NR53.Wedge NR53.Phys NR53.Front NR53.Repair NR53.Repair.Actual.Middle NR15.Ridge
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H k d t : ℕ} {i j : Fin n}
  {a b c : Deck F n} {p : Mouth.Scale} {f : Set (Fin n) → ℕ} {γ : Fin n → Bool}
  {δ : Fin n → ℕ} {z : Cabinet F} {S : Set (Fin n)}
  {u u₀ u₁ : Bank.Old F n} {χ : Fin n → Bool}
  {root : Fin n → Fin n} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {r : Actual.Middle.Layer F n} {g : Bank.Page} {y : Slope.Panel F}

def bill (f : Set (Fin n) → ℕ) (a : Deck F n) (i : Fin n) (d : ℕ) :=
  duration (a.pole i) d * f (zone a d i)
def value (f : Set (Fin n) → ℕ) (a : Deck F n) (i : Fin n) :=
  ∑ d ∈ range (high a i), bill f a i d

def mark (p : Mouth.Scale) (S : Set (Fin n)) : ℕ := if p.2.2 < Mouth.mass p S then 1 else 0

def tall (p : Mouth.Scale) (H : ℕ) (a : Deck F n) :=
  ∀ i, value (mark p) a i ≤ H
def system (u : Bank.Old F n) : Deck F n := ⟨u.owner,u.pile⟩

theorem zero (a : Deck F n) (i : Fin n) :
    zone a 0 i = Slope.bundle a.pin i := by
  ext j
  change 0 ≤ high a j ∧ a.pin j = a.pin i ↔ a.pin j = a.pin i
  exact and_iff_right (Nat.zero_le _)

theorem aligned (v₀ : Roots root u.owner χ u.price u.pile u.matrix M) :
    Aligned (system u) := by
  let a := system u
  have l (i : Fin n) (d) (h : d ≤ high a i) :
      u.owner (tip a d i) = u.owner i ∧ d ≤ high a (tip a d i) ∧
      tip a d (tip a d i) = tip a d i ∧ (d < high a i → coeff a d (tip a d i) = 0) := by
    obtain ⟨P,e⟩ := v₀.shelves _ (v₀.fixed i)
    obtain ⟨b,j,o,c⟩ := Ridge.shelf e (fun l _ => v₀.valid l) (i:=i) rfl h
    refine ⟨b,j,?_,fun t => (c t).2⟩
    have w : u.owner (tip a d i) = u.owner i := b
    change Ridge.head (u.owner (tip a d i)) _ _ d = _
    rw [w]
    exact o
  exact ⟨fun i d w => (l i d w).2.1,fun i d w => (l i d w).2.2.1,
    fun i d w => (l i d w).1,fun i d w => (l i d w.le).2.2.2 w⟩

theorem raised (f : Set (Fin n) → ℕ) (q : Bump a b δ) (v : Aligned b)
    (x : Raised a b i) (h : δ i = 1) :
    value f b i = value f a i + (b.pole i).1*f (zone b 0 i) := by
  unfold value
  rw [q.height,h,sum_range_succ',add_comm]
  have e : bill f b i 0 = (b.pole i).1*f (zone b 0 i) := rfl
  rw [e,add_comm]
  refine congrArg (· + _) (sum_congr rfl ?_)
  intro d g
  have m := mem_range.mp g
  have y := q.region v m.le
  rw [h] at y
  rw [bill,bill,y]
  congr 1
  cases d with
  | zero => exact x.prev.len.symm
  | succ d => rw [duration,duration,cell_step x.prev (Nat.lt_of_succ_lt m)]

end NR15.Meter
