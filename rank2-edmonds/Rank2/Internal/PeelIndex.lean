import Rank2.Internal.PeelLoad

/-! The wire projections for the stored cut, vertices, and equations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Chase.Paid
open History Internal Peel Peel.Machine
variable {m n k w h h' : ℕ} {K : Type} [Field K] [DecidableEq K]
  {l : Log m K} {g : Gauge K} {W : Wire} {x₀ : W K}
  {raw : Code W (Flat.Weights m)} {val : Line m → Code W Scalar}
  {v : Line m → K} {e : Line m}

def cut : Code (Bench W m) Index := (headers.seq .fst).seq .fst

def vertex (k : ℕ) : Code (Bench W m) (Vertex (2*m)) :=
  let rest := (headers.seq .fst).seq .snd
  if hk : k < 2*m then .atIdx ((rest.seq .snd).seq .fst) ⟨k,hk⟩ else rest.seq .fst

def row (k : ℕ) : Code (Bench W m) (Vertex (2*m)) :=
  let rest := (headers.seq .fst).seq .snd
  if hk : k < 2*m then .atIdx ((rest.seq .snd).seq .snd) ⟨k,hk⟩ else rest.seq .fst

theorem cut_ok (hl : l.Sound g h) (x₀ : W K) (e : Line m) :
    Cost g cut (bench x₀ l e) (tail l.page e) 0 0 := by
  rw [←path_cut hl]
  exact (headers_ok g x₀ l e).left.left

theorem vertex_ok (hl : l.Sound g h) (x₀ : W K) (e : Line m) (hk : k ≤ 2*m) :
    Cost g (vertex k) (bench x₀ l e) (encode m (jump l.page e k)) 2 0 := by
  have hu := (headers_ok g x₀ l e).left.right
  rw [←path_step hl e hk]
  simp only [vertex,Trail.atStep]
  split
  · exact hu.right.left.get _
  exact hu.left.weaken (by decide) le_rfl

theorem row_ok (hl : l.Sound g h) (x₀ : W K) (e : Line m) (hk : k < 2*m) :
    Cost g (row k) (bench x₀ l e) (encode m (pick l.page (jump l.page e k))) 2 0 := by
  have hu := (headers_ok g x₀ l e).left.right
  rw [←path_eqn hl e hk]
  simp only [row,Trail.rowAt,dite_eq_left hk]
  exact hu.right.right.get _

end Rank2.Local.Chase.Paid
