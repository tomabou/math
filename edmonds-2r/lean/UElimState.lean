import UCore
import UElimBounds

/-! # Stored data and invariants for uniform elimination

The controller stores the pivot indices and scalar addresses. Its state
contains the padded inverse, the two complementary projections and the
residual. The mathematical values of the stored arrays occur only in
the correctness proof.
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform

/-- The selected minor and the addresses of its padded inverse. -/
structure ElimResult (J K : Type) where
  r : ℕ
  f : Fin r → J
  g : Fin r → K
  inv : Matrix K J Slot

namespace Pivoting

structure State (J K : Type) where
  result : ElimResult J K
  left : Matrix J J Slot
  right : Matrix K K Slot
  residual : Matrix J K Slot

variable {J K F : Type} [Field F] [Height F] {s t : Tape F} {b B N H : ℕ}

/-- A single outer-product update. The sign is positive for the padded
inverse and negative for the other three arrays. -/
def cell (pos : Bool) (a p x y : Slot) : Job Slot := do
  let u ← Job.inv p
  let v ← Job.mul x y
  let z ← Job.mul u v
  if pos then Job.add a z else Job.sub a z

theorem col {A : Matrix J K Slot} {M : Matrix J K F}
    (a : s.Mat A M b) (j : K) : s.Vec (A.col j) (M.col j) b := fun i => a i j

theorem row {A : Matrix J K Slot} {M : Matrix J K F}
    (a : s.Mat A M b) (i : J) : s.Vec (A.row i) (M.row i) b := fun j => a i j

theorem resize {A : Matrix J K Slot} {M : Matrix J K F}
    (a : s.Mat A M H) (small : ∀ i j, ht (M i j) ≤ b) : s.Mat A M b :=
  fun i j => ⟨(a i j).valid,(a i j).eq,small i j⟩

variable [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    {A : Matrix J K Slot} {M : Matrix J K F} {G : Matrix K J F} {w : State J K}

structure Good (s : Tape F) (w : State J K) (M : Matrix J K F) (G : Matrix K J F)
    (b : ℕ) : Prop where
  pivots : Elim.Valid M G w.result.f w.result.g
  inv : s.Mat w.result.inv G b
  left : s.Mat w.left (Elim.left M G) b
  right : s.Mat w.right (Elim.right M G) b
  residual : s.Mat w.residual (Elim.residual M G) b

theorem Good.use (v : Good s w M G b) (st : s ≤ t) : Good t w M G b :=
  ⟨v.pivots,v.inv.use st,v.left.use st,v.right.use st,v.residual.use st⟩

/-- The selected minor bounds the actual entries after the update.
The algorithm does not recompute the minor or its determinant. -/
theorem Good.tighten (v : Good s w M G H) (a : s.Mat A M B)
    (hJ : Fintype.card J ≤ N) (hK : Fintype.card K ≤ N) :
    Good s w M G (Elim.stageHt N B) := by
  obtain ⟨g,l,r,m⟩ := v.pivots.sizes hJ hK (fun i j => (a i j).bound)
  exact ⟨v.pivots,resize v.inv g,resize v.left l,resize v.right r,resize v.residual m⟩

def Success (M : Matrix J K F) (H : ℕ) (s : Tape F) (z : ElimResult J K) : Prop :=
  ∃ G : Matrix K J F, s.Mat z.inv G H ∧
    Elim.Valid M G z.f z.g ∧ M * G * M = M ∧ M.rank = z.r

theorem Good.finish (v : Good s w M G (Elim.stageHt N B)) (z : Elim.residual M G = 0) :
    Success M (hElim N B) s w.result := by
  have h := Elim.stage_max N B
  exact ⟨G,v.inv.mono (by omega),v.pivots,v.pivots.finished z⟩

theorem cell_checked [DecidableEq F] (pos : Bool) {a p x y : Slot} {m d u v : F}
    (ha : s.Val a m b) (hp : s.Val p d b) (hx : s.Val x u b) (hy : s.Val y v b)
    (nz : d ≠ 0) (size : 4 * b + 4 ≤ H) :
    Checks s (cell pos a p x y) 24 H (fun t z => t.Val z (Elim.cell pos m d u v) H) := by
  unfold cell
  refine (Checks.inv hp nz).bind' (d := 18) (by decide) (by omega) ?_
  intro t st i ip
  refine (Checks.mul (hx.use st) (hy.use st)).bind' (d := 12) (by decide) (by omega) ?_
  intro w tw j xy
  refine (Checks.mul (ip.use tw) xy).bind' (d := 6) (by decide) (by omega) ?_
  intro r wr k prod
  have old := ha.use (st.trans (tw.trans wr))
  cases pos
  · exact ((Checks.sub old prod).mono le_rfl (by omega)).map (fun _ _ _ h => h.mono (by omega))
  · exact ((Checks.add old prod).mono le_rfl (by omega)).map (fun _ _ _ h => h.mono (by omega))

end Pivoting
end SymbolicRank.Uniform
