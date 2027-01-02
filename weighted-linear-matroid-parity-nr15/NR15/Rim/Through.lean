import NR15.Rim.Fees

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rim

open NR15.Mouth
open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}
variable {s : Guide F}
variable {r₀ : Bool}

open Matrix
variable {a₀ a₁ : Deck F n} {L : List (Stroke F n)}
  {G : Matrix (Fin n) (Fin n) F} {w : Glass F}


theorem splice (j : Journey a₀ a₁ L G)
    (e : GridAt A u b X a₀ (width a₀ a₁ L)) :
    GridAt A u b (fun v => G *ᵥ X v) a₁ (width a₁ a₀ (reverse L)) := by
  intro i l k m
  rw [e i l k m,Ridge.width,Ridge.width,j.trail.low_reverse]
  simpa only [atDepth,one_mulVec] using j.carries (X k) i _ le_rfl

abbrev Job (F : Type) := Box × (Scale × Glass F) × Glass F × Mem ℤ × Grid F

def here (v : Job F) : Guide F :=
  (v.2.1.2,lead v.2.1.1 v.2.1.2 v.1.2.1)
def dimension (v : Job F) := (v.1.1,v.1.2.1)
def left (v : Job F) : Args F := (dimension v,(v.2.2.1,0,0),v.2.2.2.2)
def right (v : Job F) : Args F := (dimension v,here v,dropped (left v))
def canvas (v : Job F) : Plot F := (v.1,here v,v.2.2.2.1,lifted (right v))
def drive (v : Job F) := painted (canvas v)

def task (p : Scale) (z w : Glass F) (f : Mem ℤ) (A : Grid F) (u b t H : ℕ) : Job F :=
  (((u,b),t,H),(p,w),z,f,A)

structure Passage (p : Scale) (a₀ a₁ : Deck F n) (χ : Fin n → Bool) (π : Fin n → ℤ)
    (L : List (Stroke F n)) (G : Matrix (Fin n) (Fin n) F) (z w : Glass F) (f : Mem ℤ)
    (u b t H N D : ℕ) : Prop where
  actual : Journey a₀ a₁ L G
  before : Firm a₀ χ
  after : Firm a₁ χ
  lower : Reads a₀ (width a₀ a₁ L) z
  upper : Reads a₁ (width a₁ a₀ (reverse L)) w
  price : ∀ i : Fin n, f i.val = π i
  shade : Bright a₁ π χ (width a₁ a₀ (reverse L))
  size : L.length ≤ t
  budget : mass p (live (width a₁ a₀ (reverse L))) ≤ 2*p.2.2
  depth : ∀ h, Chief p a₁ (width a₁ a₀ (reverse L)) h →
    Mouth.Bound a₁ π h (cut p a₁ (width a₁ a₀ (reverse L)) h) D
  rows : FitsRows χ u
  pos : 0 < u
  slab : 0 < H
  fits : t ≤ H
  window : min b u ≤ H*H
  horizontal : b ≤ N
  vertical : u ≤ N


end NR15.Rim
