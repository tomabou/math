import FastLDMI.TS2.Probe.Signal

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Probe

open Physical Compress
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m E : ℕ} {d : Fin a → V} {e : Fin n → V}
    {X : Info V K} {p : Place a n m} {z : State a K}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {Y : Matrix (Fin n) (Fin m) K}
    {u : Fin m → Clock.Row a K} {r : Clock.Row a K}
    {o : Local.Desk K}

variable {v : Linked mode P C D d e x h φ L X p z}

def square (p : Place a n m) (z : State a K) :=
  z.grade.submatrix (p.mark ∘ p.rim) (p.mark ∘ p.rim)

def front (p : Place a n m) (u : Fin m → Clock.Row a K) :=
  Matrix.of fun i j => u j (p.mark i)

def product (p : Place a n m) (z : State a K) (u : Fin m → Clock.Row a K) :=
  front p u * (square p z)ᵀ

namespace Linked
variable (v : Linked mode P C D d e x h φ L X p z)
include v

theorem basis : Span (· ∈ Rim (p.slots X e) p.heavy) p.rim :=
  ⟨v.loc.dense.1,fun i => v.loc.dense.mem.mpr ⟨i,rfl⟩,fun _ b => v.loc.dense.mem.mp b⟩

theorem match_at (i : Fin n) (j : Fin m) :
    product p z (image p d x z) i j = X.contact x e i (p.rim j) := by
  rw [Info.contact,gram_eq,←Matrix.mul_assoc,Matrix.mul_apply,product,Matrix.mul_apply]
  let A := X.grade.submatrix e e
  let R := fun k => (A * cutB e x) i k * A (p.rim j) k
  have w : ∀ k, k ∉ Rim (p.slots X e) p.heavy → R k = 0 := by
    intro k a
    have b := v.ready.side v.inner (v.loc.frame X) v.loc.fixed (v.basis.mem j) a
    exact mul_eq_zero_of_right _ b
  change _ = ∑ k, R k
  rw [←v.basis.sum R w]
  apply sum_congr rfl
  intro l _
  simp only [front,of_apply,v.edge,R,A,transpose_apply,square,submatrix_apply,
    Function.comp_apply,v.memory.rows,v.loc.table]

end Linked

end Probe

end
end FastLDMI.TS2
