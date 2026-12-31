import NR53.InitLabPeriodInterior
import NR53.PageParts
import NR53.PageOrigin
import NR53.PageProgram

/-! A local card supplies the exact contact display, including the source column. Only order, side and active-class data are needed outside its cell. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F} {w v : ℤ}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Groups
variable {o : Mem Packing.Info} {val : Mem ℤ} {l₀ : Mem Pointer} {g₀ : Grid F}

namespace OpenCard
variable (c : OpenCard B a γ s p u j L t P)

include c

theorem ready (o₀ : ∀ i : Fin n, (o i.val).1 = (a.pin i).val)
    (m : ∀ i : Fin n, (o i.val).2.1 = true ↔ i ∈ L)
    (z : ∀ i : Fin n, (o i.val).2.2 = γ i) :
    Packing.Ready (Packing.layout n n o) (a.hubs B L) (a.active L) := by
  refine ⟨rfl,o₀,fun i => (m i).trans (c.live_iff i).symm,?_,Subtype.val_injective⟩
  change (a.hubs B L).Slim (fun i : Fin n => (o i.val).2.2)
  rw [funext z]
  exact c.slim.slim _ _

theorem contact
    (z : ∀ i, s i = Packing.sign (γ i))
    (r : ∀ i : Fin n, (o i.val).2.2 = γ i)
    (src : ∀ i ∈ L, g₀ n i.val = Partition.ray B j L i)
    (down : ∀ i ∈ L, g₀ i.val n = -Partition.ray B j L i)
    (cell : ∀ i ∈ L, ∀ k ∈ L, g₀ i.val k.val = (a.family B L).B i k) :
    Packing.Contact (Packing.layout n n o)
      ((a.hubs B L).inputRow (Partition.ray B j L)) (a.active L) g₀ (!γ j) := by
  have b (i : Fin n) (m : (!γ j) = (o i.val).2.2) : Partition.ray B j L i = 0 := by
    by_contra q
    have v := m.trans ((r i).trans (c.chromatic z _ q))
    cases e : γ j <;> simp [e] at v
  refine ⟨fun i k e _ => c.zero i k e,?_,?_⟩
  · rintro ((_ | _) | i) y ((_ | _) | k) h d e q <;>
      first | exact (d rfl).elim | exact (e rfl).elim | skip
    · rfl
    · exact b _ q
    · change -Partition.ray B j L i = 0
      rw [b _ q.symm,neg_zero]
    change (a.family B L).B i k = 0
    by_contra v
    have a := (r i).symm.trans (q.trans ((r k).trans (c.graded z i k v)))
    cases e : γ i <;> simp [e] at a
  rintro ((_ | _) | i) y ((_ | _) | k) h d e q v _ <;>
    first | exact (d rfl).elim | exact (e rfl).elim | skip
  · exact (Bool.false_ne_true (v.symm.trans q)).elim
  · exact src _ ((c.live_iff _).mp h)
  · exact down _ ((c.live_iff _).mp y)
  exact cell _ ((c.live_iff _).mp y) _ ((c.live_iff _).mp h)

end OpenCard

/-! Build a page from current arrays. The contact matrix is read entry by entry from the corresponding physical stack, without creating a second square table. -/
section

abbrev LayoutIn (F : Type) := (ℕ × ℕ) × (Mem ℕ × Mem Bool × Mem Bool) ×
  (Mem ℤ × Mem (Pile F)) × Mem Pointer

namespace LayoutIn
variable (x : LayoutIn F)

def width₀ := x.1.1
def pivot := x.1.2
def route (i : ℕ) : Packing.Info := (x.2.1.1 i,x.2.1.2.1 i,x.2.1.2.2 i)
def info := tab (0,false,false) x.width₀ x.route
def board := Packing.layout x.width₀ x.width₀ x.info
def piles := x.2.2.1.2
def get (i : ℕ) := Pile.top (x.piles i)
def price (i : ℕ) :=
  let t := (x.piles i).1
  if x.pivot = i then x.2.2.1.1 i - (t:ℤ) else x.2.2.1.1 i + (t:ℤ)
def grades := tab 0 x.width₀ x.price
def row (i : ℕ) :=
  if x.price x.pivot = x.price i then
    (x.get i).2.2.1 + (if x.pivot = i then (1:F) else 0)
  else 0
def value (i k : ℕ) :=
  if i = x.width₀ then x.row k
  else if k = x.width₀ then 0 - x.row i
  else if x.price i + x.price k = 0 then edge (x.get i).2.2.2 i k else 0
def bit := !(x.2.1.2.2 x.pivot)
def page := x.board.inner x.value x.grades x.bit x.pivot x.2.2.2

end LayoutIn

structure Displayed (x : LayoutIn F) (a : Partition n) (γ : Fin n → Bool)
    (p : Fin n → ℤ) (u : Fin n → Pile F) (j : Fin n) (L : Set (Fin n)) : Prop where
  dim : x.width₀ = n
  pivot : x.pivot = j.val
  owner : ∀ i : Fin n, x.2.1.1 i.val = (a.pin i).val
  active : ∀ i : Fin n, x.2.1.2.1 i.val = true ↔ i ∈ L
  color : ∀ i : Fin n, x.2.1.2.2 i.val = γ i
  price : ∀ i ∈ L, x.2.2.1.1 i.val = p i
  saved : ∀ i ∈ L, Pile.Same (u i) (x.piles i.val)

end

end NR53.Branched.Rescan.Period
