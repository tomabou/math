import FastLDMI.Leap.Stretch

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

namespace High
variable (z : Scene P C x L) (t : Beam C x.q p f) (v : High C x p f h)
include z v t

theorem root (s : 0 < u) :
    Real (subproblem C P) (fun i => x.m i = x.m h) (x.m h)
      (upward C x h u) ((sweep x h f).forward * L)
      (lengthen x (sweep x h f) h u (x.m h)) := by
  obtain ⟨l,g,b,a,w⟩ := v.old
  have y := Prune.fixedNode z.forest (z.forest.fixed h trivial)
  rw [w] at y
  rw [lengthen,if_pos rfl,w,Grove.prolong]
  cases y with
  | fork r kids =>
    have e := one v
    have a := r.retouch ((coherent z h f).retouch e L) e
      (fun i _ n => bound t v i n) (move z v u) (add_pos r.positive s)
    exact .fork (Prune.rewrite_row a (fun i k => Grove.row_eq w k _)) kids

theorem all (s : 0 < u) (i : V) :
    Real (subproblem C P) (fun j => x.m j = x.m i) (x.m i)
      (upward C x h u) ((sweep x h f).forward * L)
      (lengthen x (sweep x h f) h u (x.m i)) := by
  by_cases b : x.m i = x.m h
  · rw [b]; exact root z t v s
  rw [lengthen,if_neg b]
  have e (j : V) (k : x.m j = x.m i) : j ∉ C := mt (iff z v j).mpr (k.symm ▸ b)
  apply (Prune.fixedNode z.forest (z.forest.fixed i trivial)).congr rfl
  refine ⟨fun j k => if_neg (e j k),?_⟩
  intro j l d _
  exact Decision.unchanged (coherent z h f) (fun r m =>
    by simp [sweep,t.localize r (e _ (m.trans d))]) _ _

omit t in
theorem contact : x.B = exterior x.m ((sweep x h f).forward * L) (subproblem C P).mat := by
  let d := sweep x h f
  ext i j
  rw [zero z v.fit.1,exterior,of_apply,(coherent z h f).update]
  split
  · rfl
  rename_i n
  have w : d.group i ≠ d.group j := n
  have b : (0 : Matrix V V K) = x.B := (zero z v.fit.1).symm
  have c := (coherent z h f).congr (A:=x.B)
    (B:=Table.inBasis L (-(subproblem C P).mat)) w (by
      intro r s g
      rw [z.forest.whole.2.2,exterior,of_apply,if_neg (show x.m r ≠ x.m s from g)])
  rw [← c,← b,Decision.transformed,Matrix.mul_zero,Matrix.zero_mul]

theorem scene (s : 0 < u) :
    Scene P C (raised C x h f u) ((sweep x h f).forward * L) := by
  have c := coherent z h f
  refine ⟨Forest.of_all (alt z.skew C) (fun _ => z.forest.fixed _ trivial)
    (c.localForward.mul z.forest.whole.1)
    (by rw [det_mul]; exact c.unit.mul z.forest.whole.2.1)
    (contact (x:=x) z v) ?_ (all (x:=x) z t v s),z.ordinary,z.skew⟩
  intro i j e
  exact (e (by change x.B i j = 0; rw [zero z v.fit.1]; rfl)).elim
end High


end
end FastLDMI.Leap
