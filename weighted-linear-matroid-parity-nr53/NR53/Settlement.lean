import NR53.TrueDepth
import NR53.LowerView
import NR53.OffsetEntry

/-! Normalize the forest by cutting off one top branch.
The transformation starts from recorded data, including at
positive lengths. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {d : Plate F n} {P : FamilyOut F (Fin n)}
  {K : Matrix (Fin n) (Fin n) F}
variable {t : ℕ}
structure Branch (s p : Fin n → ℤ) (h : Fin n → Pile F) (a : Fin n → Fin n)
    (j : Fin n) (d : Plate F n) (P : FamilyOut F (Fin n)) (t : ℕ) : Prop where
  fixed : a j = j
  pos : 0 < t
  len : ∀ i, a i = j → (h i).1 = t
  price : ∀ i, a i = j → p i = stretch d.price j (t:ℤ) i
  info : d.Inside s j {i | a i = j} P
  points : d.Points h {i | a i = j}
  lower : ∀ k ∈ centers d.pin {i | a i = j}, Shelf s d.price d.old k (d.cell k) (d.parts k)

structure Settlement (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (s p : Fin n → ℤ) (h : Fin n → Pile F) (a : Fin n → Fin n)
    (B : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F) : Prop where
  view : View A root h a B u
  sign : ∀ i, s i = 1 ∨ s i = -1
  shelf : ∀ j, a j = j → ∃ P, Shelf s p h j {i | a i = j} P
  valid : ∀ i, TrueDepth (h i)
  alt : Alt B
  clean : ∀ i k, a i = a k → B i k = 0

def mass (h : Fin n → Pile F) := ∑ i, (h i).2.1

def startPrices (h : Fin n → Pile F) (a : Fin n → Fin n) (p : Fin n → ℤ) (i : Fin n) :=
  originalPrice i (a i) (p i) (h i)

theorem Settlement.find (q : Settlement A root s p h a B u) (z : (h i).2.1 ≠ 0) :
    ∃ d P t, Branch s p h a (a i) d P t := by
  obtain ⟨P,m⟩ := q.shelf _ (q.view.fixed i)
  cases m with
  | flat _ _ e _ => exact (z ((q.valid i).head.mp (e i rfl))).elim
  | @high _ _ _ _ _ d t g _ b c e y m l _ _ =>
    exact ⟨d,_,t,⟨g,b,c,e,m,y,l⟩⟩

def replacePart {Y : Type} (a : Fin n → Fin n) (j : Fin n) (y z : Fin n → Y)
    (i : Fin n) := if a i = j then y i else z i

namespace PlateUse
def pin (a : Fin n → Fin n) (j : Fin n) (d : Plate F n) := replacePart a j d.pin a
def earlier (a : Fin n → Fin n) (j : Fin n) (d : Plate F n) (p : Fin n → ℤ) :=
  replacePart a j d.price p
def previous (a : Fin n → Fin n) (j : Fin n) (d : Plate F n) (h : Fin n → Pile F) :=
  replacePart a j d.old h
def scalar (a : Fin n → Fin n) (j : Fin n) (d : Plate F n) :=
  replacePart a j d.scalar 0
def block (a : Fin n → Fin n) (j : Fin n) (d : Plate F n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i k => if a i = j ∧ a k = j then d.K i k else 0
def prior (a : Fin n → Fin n) (j : Fin n) (d : Plate F n) (B : Matrix (Fin n) (Fin n) F) :=
  block a j d + singleShear j (scalar a j d) B

end PlateUse
end NR53.Phys
