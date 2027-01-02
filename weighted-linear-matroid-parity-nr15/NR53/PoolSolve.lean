import NR53.PoolSides

/-! Uniform program for both sets of responses. The only remaining costs supplied by callers are the actual recursively requested child routines. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}
variable [DecidableEq F] {J : Type*} {T : J → ℝ}

namespace Requests
variable {X A : Type} {L : Requests F X Y J} {R : Requests F A Y J}
  {E : J → Grid F}

def Setup (L : Requests F X Y J) (R : Requests F A Y J) (E : J → Grid F) :=
  ∀ i, Proper (L.pool i) (R.pool i) (E i) L.emptyId R.emptyId (L.get i) (R.get i)

variable {s : ℝ} (a : L.Setup R E) (h : ProductSpec F s (fun n b => b ≤ n)) (k : 2 < s)
include a h k

theorem Setup.criteria :
    L.batch.Criteria R.batch E s
      (fun i => Produced (L.pool i) L.emptyId (L.get i))
      (fun i => Produced (R.pool i) R.emptyId (R.get i)) :=
  ⟨⟨h,k,fun i => (a i).pos,fun i => (a i).lt⟩,
    ⟨h,k,fun i => (a i).pos.trans_eq (a i).dim.symm,fun i => (a i).rt⟩,
    fun i => (a i).dim,fun i => (a i).validL,fun i => (a i).validR,
    fun i => (a i).start,fun i => (a i).passL.pass,fun i => (a i).passR.pass⟩

theorem Setup.solved (i : J) :
    Solved (L.pool i) (R.pool i) (E i) L.emptyId R.emptyId
      (L.get i) (R.get i) (L.batch.both R.batch E i) := by
  obtain ⟨u,v,z⟩ := (a.criteria h k).correct i
  exact ⟨u,v,z⟩

end Requests

end Pool
end NR53.Substitute
