import GMP.Locality.Program
import GMP.Bounded.Program

/-!
# Support with the guarded sparse library

A proof for the original log alone would not suffice. The guarded
library changes the number of loads, for instance on a rejected
sparse probe. We compute support for its actual physical trace.
-/

namespace GMP.Execution.Locality.Guarded

open Ownership Ownership.Layout ScalarTrace
open Physical (only)

variable {F X Y : Type} {all : Visible F} {a : Layout F X}

def Observes (all : Visible F) (a : Layout F X) (r : X → Physical.Run Y) : Prop :=
  ∃ f : X → Log Y, (∀ x, r x = only (f x)) ∧ Observed all a f

def Traces (all : Visible F) (a : Layout F X) (b : Layout F Y)
    (r : X → Physical.Run Y) : Prop :=
  ∃ f : X → Log Y, (∀ x, r x = only (f x)) ∧ Supported all a b f

variable [Field F] [DecidableEq F]

private theorem term {e : ScalarTerm F X Y} (h : Reads e a)
    (same : ∀ x, e.Safe x = only (e.eval x)) : Observes all a e.Safe :=
  ⟨_,same,scalar h⟩

theorem guarded {e : ScalarTerm F X Y} (h : Reads e a) : Observes all a e.Safe := by
  induction h with
  | value v => exact term (.value v) fun _ => rfl
  | idx u v => exact term (.idx u v) fun _ => rfl
  | field u v => exact term (.field u v) fun _ => rfl
  | zero u => exact term (.zero u) fun _ => rfl
  | neg u => exact term (.neg u) fun _ => rfl
  | conj u v => exact term (.conj u v) fun _ => rfl
  | disj u v => exact term (.disj u v) fun _ => rfl
  | read u i v => exact term (.read u i v) fun _ => rfl
  | sparse =>
    refine ⟨fun x => (x.1.value x.2,Bounded.loadEvents x.1.size x.2),
      fun x => Bounded.read_only F x.1 x.2,?_⟩
    apply Observed.fixed
    intro t x y r
    have eq : x = y := Prod.ext r.left r.right
    rw [eq]
  | size v => exact term (.size v) fun _ => rfl
  | @branch X Y a g p q _ _ _ gate lhs rhs =>
    obtain ⟨b,bh,bv⟩ := gate
    obtain ⟨f,fh,fv⟩ := lhs
    obtain ⟨j,jh,jv⟩ := rhs
    let d := plain (resultFormat p)
    refine ⟨_,?_,(Supported.branch bv (fv.implies d) (jv.implies d)).plainResult⟩
    intro x
    rw [ScalarTerm.Safe,bh,fh,jh]
    exact Physical.choose_only _ _ _
  | @bind X Y Z a p q _ _ lhs rhs =>
    obtain ⟨f,fh,fv⟩ := lhs
    obtain ⟨j,jh,jv⟩ := rhs
    refine ⟨_,?_,((fv.implies (plain (resultFormat p))).bind
      (jv.implies (plain (resultFormat q)))).plainResult⟩
    intro x
    simp only [ScalarTerm.Safe,fh,jh]
    exact Physical.join_only _ (fun y => j (x,y))
  | @input X Y Z a b v p h _ hp =>
    obtain ⟨f,fh,fv⟩ := hp
    exact ⟨_,fun x => fh (v.run x),((fv.implies (plain (resultFormat p))).input
      (f := v.run) (fun r => Agree.view h r)).plainResult⟩

end GMP.Execution.Locality.Guarded
