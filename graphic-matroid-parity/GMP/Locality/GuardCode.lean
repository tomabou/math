import GMP.Locality.GuardTerms

/-! # Agreement for complete programs with the guarded sparse library -/

namespace GMP.Execution.Locality.Guarded

open Ownership Ownership.Layout ScalarTrace
open Physical (only)

variable {F X Y : Type} {all : Visible F} {a : Layout F X} {b : Layout F Y}
  [Field F] [DecidableEq F]

private theorem ordinary {p : Code F X Y} (h : Typed p a b)
    (same : ∀ x, p.Safe x = only (p.eval x)) : Traces all a b p.Safe :=
  ⟨_,same,program all h⟩

theorem code (all : Visible F) {p : Code F X Y} (h : Typed p a b) :
    Traces all a b p.Safe := by
  induction h with
  | value h => exact ordinary (.value h) fun _ => rfl
  | observe h =>
    obtain ⟨f,fh,fv⟩ := guarded (all := all) h
    exact ⟨_,fh,fv.implies _⟩
  | @input X Y Z a b c v q h _ ih =>
    obtain ⟨f,fh,fv⟩ := ih
    exact ⟨_,fun x => fh (v.run x),fv.input (f := v.run) (fun r => Agree.move h r)⟩
  | @output X Y Z a b c p v _ h ih =>
    obtain ⟨f,fh,fv⟩ := ih
    refine ⟨_,?_,fv.output (f := v.run) (fun r => Agree.move h r)⟩
    intro x
    rw [Code.Safe,fh]
    exact Physical.post_only _ _
  | frame _ ih =>
    obtain ⟨f,fh,fv⟩ := ih
    refine ⟨_,?_,fv.frame⟩
    intro x
    rw [Code.Safe,funext fh]
    exact Physical.carry_only f _
  | branch h _ _ l r =>
    obtain ⟨b,bh,bv⟩ := guarded (all := all) h
    obtain ⟨f,fh,fv⟩ := l
    obtain ⟨j,jh,jv⟩ := r
    refine ⟨_,?_,Supported.branch bv fv jv⟩
    intro x
    rw [Code.Safe,bh,fh,jh]
    exact Physical.choose_only _ _ _
  | @bind X Y Z a c p q h _ ih =>
    obtain ⟨f,fh,fv⟩ := guarded (all := all) h
    obtain ⟨j,jh,jv⟩ := ih
    refine ⟨_,?_,(fv.implies (plain (resultFormat p))).bind jv⟩
    intro x
    simp only [Code.Safe,fh,jh]
    exact Physical.join_only _ (fun y => j (x,y))
  | @invoke X W Y Z a b c d v p q h _ _ lhs rhs =>
    obtain ⟨f,fh,fv⟩ := lhs
    obtain ⟨j,jh,jv⟩ := rhs
    refine ⟨_,?_,(fv.input (f := v.run) (fun r => Agree.view h r)).bind jv⟩
    intro x
    simp only [Code.Safe,fh,jh]
    exact Physical.join_only _ (fun y => j (x,y))
  | pipe _ _ l r =>
    obtain ⟨f,fh,fv⟩ := l
    obtain ⟨j,jh,jv⟩ := r
    refine ⟨_,?_,fv.pipe jv⟩
    intro x
    rw [Code.Safe,fh,funext jh]
    exact Physical.join_only _ j
  | alloc n v => exact ordinary (.alloc n v) fun _ => rfl
  | extend n v => exact ordinary (.extend n v) fun _ => rfl
  | update m i v => exact ordinary (.update m i v) fun _ => rfl
  | store m i v => exact ordinary (.store m i v) fun _ => rfl
  | reserve =>
    refine ⟨fun n => ((Table.make n).1,Bounded.headerEvents),Bounded.reserve_only F,?_⟩
    apply Supported.fixed
    intro t x y r
    have eq : x = y := r
    subst y
    exact ⟨.refl _ _,rfl⟩
  | sparseWrite =>
    refine ⟨fun x => ((Table.write x).1,Bounded.updateEvents x.1.size x.2.1),
      fun x => Bounded.write_only F x.1 x.2.1 x.2.2,?_⟩
    apply Supported.fixed
    intro t x y r
    have eq : x = y := Prod.ext r.left (Prod.ext r.right.left r.right.right)
    subst y
    exact ⟨.refl _ _,rfl⟩
  | fresh d => exact ordinary (.fresh d) fun _ => rfl
  | append d => exact ordinary (.append d) fun _ => rfl
  | exchange d => exact ordinary (.exchange d) fun _ => rfl
  | @loop X a n p v _ ih =>
    obtain ⟨f,fh,fv⟩ := ih
    refine ⟨_,?_,Supported.parameter (p := fun i => repeatFrom f i 0) v
      (fun i => fv.iterations i 0)⟩
    intro x
    rw [Code.Safe,funext fh]
    exact Physical.repeatFrom_only f _ _ _
  | @untilFlag X a n p v _ ih =>
    obtain ⟨f,fh,fv⟩ := ih
    refine ⟨_,?_,Supported.parameter (p := fun i => stopFrom f i 0) v
      (fun i => fv.stop i 0)⟩
    intro x
    rw [Code.Safe,funext fh]
    exact Physical.stopFrom_only f _ _ _

end GMP.Execution.Locality.Guarded
