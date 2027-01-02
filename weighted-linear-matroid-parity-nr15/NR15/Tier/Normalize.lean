import NR15.Tier.Response
import NR53.InverseCode

/-!
Numerical heavy-arm normalization. The common nonsingular side block
is inverted once and used on all contacts. Width may be smaller than
height, and even an empty batch is allowed.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Normalize
open NR53 NR53.Elim Matrix NR53.Skew
variable {F : Type} [Field F] [DecidableEq F]

def run (n q : ℕ) (X Z : Grid F) :=
  let i := invert n X
  (i.1,wide ((n,n),i.2,Z) (n+q))

def arm {n q : ℕ} (X Z : Grid F) (j : Fin q) : Option (Fin n) → F :=
  cons 1 ((block n q (run n q X Z).2).col j)

theorem regular (n q : ℕ) (X Z : Grid F) :
    (run n q X Z).1 = true ↔ Regular (block n n X) := by
  rw [run, (invert_spec n X).1, ← Matrix.mulVec_injective_iff_isUnit]
  exact ⟨fun h _ u => h (u.trans (mulVec_zero _).symm), Regular.inject⟩

theorem product (n q : ℕ) (X Z : Grid F) (r : Regular (block n n X)) :
    block n q (run n q X Z).2 = (block n n X)⁻¹ * block n q Z := by
  have a := (invert_spec n X).2 ((regular n q X Z).mpr r)
  rw [← a]
  ext i j
  have p : j.val < n+q := j.isLt.trans_le (Nat.le_add_left q _)
  simp only [run, block, wide, Matrix.of_apply, rectangle_in _ i.isLt p,
    Matrix.mul_apply, dot]

theorem solve (n q : ℕ) (X Z : Grid F) (r : Regular (block n n X)) (j : Fin q) :
    block n n X *ᵥ (block n q (run n q X Z).2).col j = (block n q Z).col j := by
  have u := Matrix.mulVec_injective_iff_isUnit.mp r.inject
  have a : block n n X * block n q (run n q X Z).2 = block n q Z := by
    rw [product n q X Z r, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u), Matrix.one_mul]
  exact congrArg (fun A : Matrix (Fin n) (Fin q) F => A.col j) a

theorem response {n q : ℕ} {X Z : Grid F} (a : Alt (block n n X))
    (r : Regular (block n n X)) (j : Fin q) :
    Response F (nullspace (border (block n n X) ((block n q Z).col j))) (arm (n := n) X Z j) :=
  let l := line_iff.mpr (r.border_line a (solve n q X Z r j))
  ⟨fun _ => l, fun _ _ => l.ne⟩

def budget (s : ℝ) (n q : ℕ) := wideTime s n (n+q)

theorem paid {I : Type*} {ε : ℝ} (slack : 0 < ε)
    (n q : I → ℕ) (X Z : I → Grid F) (pos : ∀ i, 0 < n i) :
    Paid F (fun i => ((n i,q i),X i,Z i))
      (fun i => run (n i) (q i) (X i) (Z i)) (fun i => budget (9/4+ε) (n i) (q i)) := by
  let s := (9:ℝ)/4 + ε
  have hs : 2 < s := by unfold s; linarith
  let T := fun i => budget s (n i) (q i)
  have h (i : I) : (n i:ℝ)^s ≤ T i := by
    have nz : (n i:ℝ) ≠ 0 := by exact_mod_cast (pos i).ne'
    unfold T budget wideTime
    calc
      _ = (n i:ℝ)^(s-1)*n i := by rw [← Real.rpow_add_one nz, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right ..)) (by positivity)
  have b : Budget T := ((Budget.of_nat pos).pow (by linarith)).grow h
  let a := fun i => ((n i,q i),X i,Z i)
  let m : I → Job F := fun i => ((n i,n i),(invert (n i) (X i)).2,Z i)
  have u := Paid.input (F := F) (a := a) (T := T)
  have p := square_product F ε slack
  have t := (u.fst.fst.pair u.snd.fst).seq ((paid_invert p hs n X pos).mono h)
  have j : Paid F a m T :=
    (u.fst.fst.pair u.fst.fst).pair (t.snd.pair u.snd.snd)
  have w := u.fst.thenFixed (Fixed.left.inc Fixed.right) b
  exact t.fst.pair ((j.pair w).seq (p.wide hs.le m (fun i => n i + q i) pos
    (fun i => Nat.le_add_right _ _) (fun _ => le_rfl) (fun _ => le_rfl)))

end NR15.Tier.Normalize
