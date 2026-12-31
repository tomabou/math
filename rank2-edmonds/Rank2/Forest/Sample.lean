import Rank2.Forest.Pick
import Rank2.Forest.Targets

/-! Evaluating a tagged coefficient from primitive scalar accessors.
This is used both in a one-time scan of a component and on the constant
number of sites returned by path search. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Code Run

structure Sample (A : Wire) (m : ℕ) (J : Type) where
  a : Bank A Unit (Line m)
  C : Bank A (Line m) (Line m)
  R : Bank A (Line m) J

namespace Sample

variable {A B : Wire} {m v b w h : ℕ} {K J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {z : Sample A m J}
    {a : Left m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {k : Target m J → Code A B} {l : List (Target m J)} {Q : B K → Prop}

structure Ready (g : Gauge K) (z : Sample A m J) (x : A K)
    (a : Left m K) (C : Mid m K) (R : Matrix (Line m) J K) (w h : ℕ) : Prop where
  row : Delivers g z.a x a w h
  core : Delivers g z.C x C w h
  input : Delivers g z.R x R w h

def read (z : Sample A m J) : Circuit.Reader A (Key m J (Line m))
  | .core i j => z.C i j
  | .terminal i c => z.R i c
  | .frozen j => z.a () j

def data (a : Left m K) (C : Mid m K) (R : Matrix (Line m) J K) : Palette m J (Line m) K :=
  ⟨C,R,a ()⟩

def vector (i : Fin m) : Duo.KeyVec m J (Line m) :=
  fun j => Sum.var (.frozen (i,j))

theorem observed (a : Left m K) (C : Mid m K) (R : Matrix (Line m) J K) :
    Observes (data a C R) vector a := by
  intro i
  ext u j
  cases u
  simp [Duo.row,vector,data,Palette.read]

theorem Ready.supplies (hz : z.Ready g x a C R w h) :
    Supplies g z.read x (data a C R).read w h := by
  rintro (⟨i,j⟩|⟨i,c⟩|⟨j⟩)
  · exact hz.core _ _
  · exact hz.input _ _
  · exact hz.row _ _

def value (z : Sample A m J) (t : Target m J) :=
  (localExpr vector t.c t.i t.j t.tag).eval z.read

def flag (z : Sample A m J) (t : Target m J) := Branch.nz (z.value t)

def work (w : ℕ) := 23328*(w+3)+4
def peak (h : ℕ) := 23328*(h+7)+2

theorem value_ok (hz : z.Ready g x a C R w h) (t : Target m J) :
    Gives g (z.value t) x (Tag.coeff a C (actual R t.c) t.i t.j t.tag)
      (23328*(w+3)+1) (peak h) := by
  have hv (i : Fin m) : Duo.Budget (vector (J := J) i) 3 := fun _ => le_rfl
  have ht := Sum.eval_bound hz.supplies (localExpr_weight (c := t.c) t.tag (hv t.i) (hv t.j))
  rw [localExpr_value _ (observed a C R _) (observed a C R _)] at ht
  exact ht

theorem flag_ok (hz : z.Ready g x a C R w h) (t : Target m J) :
    Meets ((z.flag t).run (height g) x)
      (decide (Tag.coeff a C (actual R t.c) t.i t.j t.tag ≠ 0)) (work w) (peak h) :=
  Branch.nz_meets (value_ok hz t)

theorem search (hz : z.Ready g x a C R w h) (fallback : Code A B)
    (hf : ∃ t ∈ l, t.fails a C R)
    (hk : ∀ t ∈ l, t.fails a C R → Runs g (k t) x Q v b) :
    Runs g (Branch.pick z.flag l k fallback) x Q
      (l.length*(work w+1)+v) (max (peak h) b) :=
  Branch.pick_prop (fun t : Target m J =>
    Tag.coeff a C (actual R t.c) t.i t.j t.tag ≠ 0) fallback (fun t _ => flag_ok hz t) hf hk

end Sample
end Rank2.Forest
