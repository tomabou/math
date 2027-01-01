import FastLDMI.Prune.Root

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Prune
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {H : Finset V} {C : V → Prop} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {g : V → K}

variable (z : Forest P All x L)
include z

theorem contact (H : Finset V) :
    (shear H x).transformed x.B = exterior x.m ((shear H x).forward * L) P.mat := by
  ext i j
  rw [exterior,of_apply,(coherent z H).update]
  by_cases g : x.m i = x.m j
  · rw [if_pos g,Motion.Code.sparse]
    have r : (shear H x).group = x.m := rfl
    have y {a b} (s : x.m a = x.m b) := z.between trivial trivial s
    rw [r,y g,y (g.trans (z.fixed _ trivial).symm),y ((z.fixed _ trivial).trans g),
      y (((z.fixed _ trivial).trans g).trans (z.fixed _ trivial).symm)]
    ring
  rw [if_neg g]
  apply (coherent z H).congr g
  intro a b e
  rw [z.whole.2.2,exterior,of_apply,if_neg (show x.m a ≠ x.m b from e)]

theorem forest (a : Alt P.mat) (H : Finset V) :
    Forest P All (trim H x) ((shear H x).forward * L) := by
  have w := coherent z H
  have t := (allowed H x).transpose
  have r : Respects (-x.q) x.q x.B := z.allowed (Span.all V)
  exact Forest.of_all a (fun _ => z.fixed _ trivial)
    (w.localForward.mul z.whole.1)
    (by rw [det_mul]; exact w.unit.mul z.whole.2.1)
    (contact z H) ((t.mul r).mul (allowed H x))
    (fun i => root z H _ (z.fixed i trivial))

theorem normal (r : x.m h = h) (v : (trim H x).nodes h = .fork l f b a)
    (m : h ∈ H) (j : V) (p : x.m j = h) (y : f j ≠ 0) :
    b.q j ≤ b.q h + 2*l := by
  change record H x h = _ at v
  rw [record,if_pos m] at v
  cases w : x.nodes h with
  | point => rw [w] at v; contradiction
  | pair T J => rw [w] at v; contradiction
  | fork l' f' b' a' =>
    rw [w] at v
    cases v
    have q := fixedNode z r
    rw [w] at q
    cases q with
    | fork u _ => exact capped r w u _ p y


end
end FastLDMI.Prune
