import NR15.Flag.RectTiles
import Mathlib.LinearAlgebra.Dual.Defs
/-! Mixed contact submatrices. A logical register relates an
address to its represented vector. Its two modes are all and
black. This relation is never passed to the machine. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}


abbrev Reg (F : Type) (N : ℕ) := Bool → ℕ → (Fin N → F) → Prop
abbrev Form (F : Type) [Field F] (N : ℕ) :=
  (Fin N → F) →ₗ[F] Dual F (Fin N → F)
abbrev Shelf := Ids × Ids

def get (a : Shelf) (c : Bool) : Ids := if c then a.2 else a.1
def member (a : Shelf) (c : Bool) (i : ℕ) := i ∈ Tile.names (get a c)
def Records (a : Shelf) (P : Reg F N) :=
  ∀ c i, member a c i ↔ ∃ v, P c i v
def Orderly (a : Shelf) := ∀ c, Set.InjOn (get a c).2 (range (get a c).1)
def Covers (B : Form F N) (P Q : Reg F N) (G : Grid F) :=
  ∀ c i u, P (!c) i u → ∀ j v, Q c j v → G i j = B u v
def Away (P : Reg F N) (a : Shelf) :=
  ∀ c i u, P c i u → ∀ e, ¬member a e i

variable {P P' Q Q' R R' : Reg F N} {a b d : Shelf}
    {B : Form F N} {A G H : Grid F} {u v : Fin N → F}

theorem Records.here (g : Records a P) (h : P c i u) : member a c i :=
  (g c i).mpr ⟨_,h⟩

theorem Covers.cut (z : Covers B P Q G) (x : P' ≤ P) (y : Q' ≤ Q) :
    Covers B P' Q' G :=
  fun c i u w j v h => z c i u (x _ _ _ w) j v (y _ _ _ h)

theorem Covers.add_left (z : Covers B P R G) (w : Covers B Q R G) :
    Covers B (P ⊔ Q) R G := by
  rintro c i u (h|h)
  · exact z c i u h
  exact w c i u h

theorem Covers.add_right (z : Covers B R P G) (w : Covers B R Q G) :
    Covers B R (P ⊔ Q) G := by
  rintro c i u h j v (e|e)
  · exact z c i u h j v e
  exact w c i u h j v e

theorem Covers.swap (z : Covers B P Q G) :
    Covers B.flip Q P (Function.swap G) := by
  intro c i u w j v h
  exact z (!c) j v ((Bool.not_not c).symm ▸ h) i u w

def readings (B : Form F N) (P : Reg F N) (c : Bool) (j : ℕ)
    (u : Fin N → F) (i : ℕ) : Dual F (Fin N → F) :=
  if i = j then B u else if h : ∃ v, P c i v then B h.choose else 0

theorem Covers.read (z : Covers B P Q G) (g : Records a P)
    (h : P (!c) j u) (f : member a (!c) i) (w : Q c k v) :
    G i k = readings B P (!c) j u i v := by
  rw [readings]
  split
  next e => subst i;exact z _ _ _ h _ _ w
  have m := (g _ _).mp f
  rw [dite_eq_left m]
  exact z _ _ _ m.choose_spec _ _ w

end NR15.Flag.Aux.Mix
