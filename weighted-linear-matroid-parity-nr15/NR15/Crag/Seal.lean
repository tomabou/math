import NR15.Crag.Arbor
import NR15.Crag.Lower
import NR15.Root.HiFolio
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crag

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge

open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s h : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
  {A B : Matrix (Fin n) (Fin n) F} {r w : Fin n → Fin n}
local notation "P" => Old.area n f
local notation "U" => Prod.fst f
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)

variable {R : Refill.File F} {L : Set (Fin n)} {D : Plate F n}
  {u v : Fin n → Fin n → F} {φ : Ext F (Fin n → F) →ₗ[F] F}
open NR15.Lith

structure Sealed (x : Cabinet F) (A B : Matrix (Fin n) (Fin n) F) (a : ℕ)
    (j : Fin n) (L : Set (Fin n)) (D : Plate F n) (v : Fin n → Fin n → F) : Prop
    extends Arbor x A a j L D v where
  price : ∀ i ∈ L, Slice.wage x (a+1) i.val = D.price i
  equal : ∀ i ∈ L, ∀ z ∈ L, D.price i + D.price z ≤ 0 → ∀ l m, Within L l →
    Within L m → colsMap v l = axis F i → colsMap v m = axis F z →
    l ⬝ᵥ A *ᵥ m = l ⬝ᵥ B *ᵥ m

def Stable (x : Cabinet F) (A B : Matrix (Fin n) (Fin n) F) (Z : Set (Fin n)) :=
  ∀ j : Fin n, ∀ a, (j,a) ∈ nodes n x → 3 < a → Disjoint (Level.cell x a j) Z →
    ∃ D v, Sealed x A B a j (Level.cell x a j) D v

theorem top (m : i ∈ Old.area n R.tape k) :
    (R.cell i.val (k+1)).1 = (R.tape.2.1.2 k).1 := by
  change (R.write i.val k _).1 = _
  change (R.flags k).2.2.2.2 i.val = true at m
  simp [File.write,m,File.flags] at *

theorem available (c : Catalog n x f) (s : Level.Sound n x) (m : (j,a) ∈ nodes n x) :
    ∃ k < U, P k = Level.cell x a j ∧ (f.2.1.2 k).1 = j.val ∧
      ∀ i ∈ P k, above f i U k = a := by
  have z := Logbook.owner s m
  obtain ⟨k,b₁,h₀,q₀⟩ := c.row j (mem_nodes.mp m).1
  change above f j U k = a at q₀
  have e : (f.2.1.2 k).1 = j.val :=
    (c.position b₁ h₀).trans (q₀.symm ▸ z.2)
  refine ⟨k,b₁,?_,e,fun i w => (Logbook.rank c.marked b₁ w h₀).trans q₀⟩
  rw [← q₀]
  exact c.group s.own s.order b₁ h₀ e

end NR15.Crag
