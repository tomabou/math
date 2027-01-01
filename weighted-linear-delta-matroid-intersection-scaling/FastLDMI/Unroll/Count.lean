import FastLDMI.Unroll.Open

/-! # Every visit increases the number of current components -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Unroll
open Polar Arbor
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Input V K} {D : Finset V} {x : Stripe V K} {i j h : V}
  {L M : Matrix V V K} {l : ℤ} {b : Bed V K} {a : V → Twig V K} {f : V → K}

def count (x : Stripe V K) := (univ.image x.m).card

omit [Field K] in
theorem count_le (x : Stripe V K) : count x ≤ Fintype.card V := card_le_univ _

namespace Opens
variable (o : Opens P D x L h l f b M a)
include o

omit [Fintype V] in
theorem node (v : x.m i = h) :
    (opening x h b a).nodes ((opening x h b a).m i) = a (b.m i) := by
  simp only [opening,if_pos v,if_pos (o.sub v)]

omit [Fintype V] in
theorem preserved (v : x.m i ≠ h) :
    (opening x h b a).nodes ((opening x h b a).m i) = x.nodes (x.m i) := by
  simp only [opening,if_neg v,o.valid.fixed]

omit [Fintype V] in
theorem real (i : V) :
    Real P (group (opening x h b a) i) ((opening x h b a).m i)
    (opening x h b a).q (restore x h L M) ((opening x h b a).nodes ((opening x h b a).m i)) := by
  by_cases v : x.m i = h
  · rw [o.node v,show (opening x h b a).m i = b.m i from if_pos v]
    exact (o.children i v).congr (o.inside v) (read_low ..)
  rw [o.preserved v,show (opening x h b a).m i = x.m i from if_neg v]
  exact (o.valid.real i).congr (o.outside v) (retained _ _ _ _ _ v)

theorem fresh (p : Alt P.mat) :
    Valid P D (opening x h b a) (restore x h L M) := by
  classical
  refine ⟨o.fixed_new,o.block,o.real,?_⟩
  intro i
  by_cases v : x.m i = h
  · let s := Span.subtype (fun i => x.m i = h)
    have t := o.branch.descend s p (o.top s)
    exact Best.congr (below o.branch.low p s t v) (o.inside v) (read_low ..)
  exact Best.congr (o.valid.best i) (o.outside v) (retained _ _ _ _ _ v)

theorem progress : count x < count (opening x h b a) := by
  let y := opening x h b a
  let s := univ.image y.m
  have e : univ.image x.m = s.image x.m := by
    rw [show s = _ from rfl,image_image]
    exact congrArg (fun g => univ.image g) (funext fun i => (o.project i).symm)
  have distinct : ¬Set.InjOn x.m ↑s := by
    intro c
    obtain ⟨i,u,v⟩ := o.branch.split
    have eq : y.m i = y.m h :=
      c (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))
        (by rw [show x.m (y.m i) = _ from o.project i,show x.m (y.m h) = _ from o.project h,
          u,o.fixed])
    simp only [y,opening,if_pos u,if_pos o.fixed] at eq
    exact v eq
  unfold count
  rw [e]
  exact lt_of_le_of_ne card_image_le (mt card_image_iff.mp distinct)

end Opens
end
end FastLDMI.Unroll
