import NR53.UncutPocket
import NR53.UncutScreen

/-! Generate the instructions for the two numerical changes from the copied result. The second set of coefficients uses the elapsed time and the two stack scalars per axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}

abbrev Back (F : Type) := Control F × Tops F × ℕ

def dropAt (a : Back F) (i : ℕ) :=
  releasedCoeff (reduced a.1) (fun k => shortTop (a.2.1 k)) a.2.2 i

def enterAt (a : Control F) (i : ℕ) := 0-factorAt (reduced a).1 i

def moves (a : Control F) (f : Mem F) : Held.Offset F := fun k =>
  if k = 0 then (0,0) else pointer k (stageKey (reduced a) (k-1)+1) (f (k-1))

def entering (a : Control F) := moves a (enterAt a)
def leaving (a : Back F) := moves a.1 (dropAt a)

theorem fixed_drop {a : X → Back F} {i : X → ℕ}
    (p : Fixed F a) (r : Fixed F i) : Fixed F (fun x => dropAt (a x) (i x)) := by
  have g := (p.fst.seq fixed_reduced).fst
  have b := p.snd.fst.get r
  have f := (((Fixed.num 0).lt b.fst).both (b.fst.eq p.snd.snd)).branch b.snd (.lit 0)
  exact (wide_at_cost g r).branch (Fixed.lit 0)
    (Fixed.by_test ((rate_cost g r).sameInt (.int 0)) (.lit 0) f)

theorem fixed_move {a : X → Control F} {f : X → Mem F} {k : X → ℕ}
    (p : Fixed F a) (i : Fixed F k) (v : Fixed F (fun x => f x (k x-1))) :
    Fixed F (fun x => moves (a x) (f x) (k x)) := by
  have b := fixed_stageKey (p.seq fixed_reduced) (i.dec (.num 1))
  exact Fixed.by_test (i.eq (.num 0)) ((Fixed.num 0).pair (.lit 0))
    ((Fixed.by_test v.isZero i (b.inc (.num 1))).pair v)

theorem fixed_enter {a : X → Control F} {k : X → ℕ}
    (p : Fixed F a) (i : Fixed F k) :
    Fixed F (fun x => entering (a x) (k x)) :=
  fixed_move (f:=fun x => enterAt (a x)) p i
    ((Fixed.lit 0).sub (factor_cost (p.seq fixed_reduced).fst (i.dec (.num 1))))

theorem fixed_leave {a : X → Back F} {k : X → ℕ}
    (p : Fixed F a) (i : Fixed F k) :
    Fixed F (fun x => leaving (a x) (k x)) :=
  fixed_move (f:=fun x => dropAt (a x)) p.fst i (fixed_drop p (i.dec (.num 1)))

end Uncut

end NR53.Phys
