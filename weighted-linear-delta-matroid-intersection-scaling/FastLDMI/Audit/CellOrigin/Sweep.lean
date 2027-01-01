import FastLDMI.Audit.CellOrigin.Buffer

/-!
# A chain of writable matrix states

Each stage computes independent factors while the current matrix is
read-only. It then changes ownership of the entire matrix to applySquare
and passes the returned matrix to the next stage. No transition in this
relation has access to an earlier matrix.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}
open Peel Shear Thaw

namespace Buffer

abbrev Flush (V K : Type) := ℕ → Finset V → List (Term V V K) →
  Matrix V V K → Pulse (Matrix V V K)

def Stage (F : Flush V K) (v : Axis V) (a : ℕ) (C : Finset V)
    (r : List (Event V K)) (A B : Matrix V V K) (u : ℕ) : Prop :=
  ∃ L t, Ready v A (rev r []).val L t ∧
    B = (F (dim a).val C L A).val ∧
    u = (dim a).time+1+((rev r []).time+1+t+1+(F (dim a).val C L A).time)

def stage (F : Flush V K) (v : Axis V) (a : ℕ) (C : Finset V)
    (r : List (Event V K)) (A : Matrix V V K) := do
  let d ← dim a
  let L ← Thaw.extract v A r
  F d C L A

theorem stage_exact (F : Flush V K) (v : Axis V) (a : ℕ) (C : Finset V)
    (r : List (Event V K)) (A : Matrix V V K) :
    let y := stage F v a C r A
    Stage F v a C r A y.val y.time := by
  simp only [stage,Thaw.extract,bind_val,bind_time]
  exact ⟨_,_,pending_ready v A (rev r []).val,rfl,rfl⟩

theorem as_stage (T : MM.Seed) (v : Axis V) (a : ℕ) (C : Finset V)
    (r : List (Event V K)) (A : Matrix V V K) :
    chain T v a C r A = stage (applySquare T v) v a C r A := rfl

theorem chain_exact (T : MM.Seed) (v : Axis V) (a : ℕ) (C : Finset V)
    (r : List (Event V K)) (A : Matrix V V K) :
    let y := chain T v a C r A
    Stage (applySquare T v) v a C r A y.val y.time := by
  rw [as_stage]
  exact stage_exact _ _ _ _ _ _

inductive Sweep (T : MM.Seed) (v : Axis V) :
    ℕ → List (Item V K) → Matrix V V K → Matrix V V K → ℕ → Prop where
  | stop (xs A) : Sweep T v 0 xs A A 1
  | nil (n A) : Sweep T v (n+1) [] A A 3
  | next {n : ℕ} {j : Item V K} {xs A B Z t r}
      (head : Stage (applySquare T v) v j.1 j.2.scope (sift j (j::xs)).val.1 A B t)
      (tail : Sweep T v n (sift j (j::xs)).val.2 B Z r) :
    Sweep T v (n+1) (j::xs) A Z
      (4+((sift j (j::xs)).time+1+(2+1+(2+1+(2+1+(2+1+(2+(t+1+r))))))))

theorem sweep_exact (T : MM.Seed) (v : Axis V) (n : ℕ) (xs : List (Item V K))
    (A : Matrix V V K) :
    let y := sweep T v n xs A
    Sweep T v n xs A y.val y.time := by
  induction n generalizing xs A with
  | zero => exact .stop xs A
  | succ n ih =>
    cases xs with
    | nil => exact .nil n A
    | cons j xs =>
      let z := (sift j (j::xs)).val
      let B := (chain T v j.1 j.2.scope z.1 A).val
      dsimp only
      rw [Thaw.sweep]
      simp only [Pulse.inspect,Thaw.descend,bind_val,bind_time,Pulse.fst,Pulse.snd,ref_time,ref_val]
      exact Sweep.next (chain_exact T v j.1 j.2.scope z.1 A) (ih z.2 B)

theorem restore_exact (T : MM.Seed) (v : Axis V) (r : List (Event V K))
    (A : Matrix V V K) :
    let x := rev r []
    let l := labels v x.val
    let p := restore T v r A
    ∃ t, Sweep T v v.len l.val A p.val t ∧ p.time = 2+(x.time+1+(l.time+1+t)) :=
  by
    simp only [Thaw.restore,bind_val,bind_time,ref_val,ref_time]
    exact ⟨_,sweep_exact T v v.len (labels v (rev r []).val).val A,rfl⟩

end Buffer

end
end FastLDMI.Audit.CellOrigin
