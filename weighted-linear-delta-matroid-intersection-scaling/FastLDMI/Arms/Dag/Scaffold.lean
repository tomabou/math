import FastLDMI.Arms.Dag.Optimal

/-! # Ordinary and second-source-only positions -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K} {s t w A L J : Finset I} {i j : I}

structure Base (M : I → Col I K) (A L : Finset I) : Prop where
  upper : Ordered M
  sub : A ⊆ L
  active : ∀ i ∈ A, Ordinary A (M i)
  special : ∀ i ∈ L, i ∉ A → Pure (M i)

def second (I K : Type) [Field K] : Col I K := ⟨0,1,0⟩

section
omit [LinearOrder I]

omit [Fintype I] in
theorem unreachable : ¬Ordinary A x ↔ x.f = 0 ∧ ∀ i ∈ A, x.r i = 0 := by
  simp [Ordinary]

omit [Fintype I] in
theorem Ratio.second (m : ¬Ordinary A x) : Ratio A (Dag.second I K) x := by
  obtain ⟨a,b⟩ := unreachable.mp m
  exact ⟨x.e,by simp [Dag.second,a],by simp [Dag.second],fun i n => by simp [Dag.second,b i n]⟩

omit [Fintype I] in
theorem Pure.unreachable (p : Pure x) : ¬Ordinary A x :=
  Dag.unreachable.mpr ⟨p.1,fun i _ => p.2 i⟩

theorem Pure.eval (p : Pure x) (u : Col I K) : u.eval x = u.e*x.e := by
  have v : x.r = 0 := funext p.2
  simp [Col.eval,p.1,v]

theorem pure_second (I K : Type) [Field K] : Pure (second I K) :=
  ⟨rfl,fun _ => rfl⟩

theorem pure_iff (m : Pure x) (b : x.e ≠ 0) :
    Two M w x y ↔ Two M w (second I K) y := by
  have l (u : Col I K) : u.eval x = 0 ↔ u.eval (second I K) = 0 := by
    rw [m.eval,(pure_second I K).eval,mul_eq_zero]
    simp [second,b]
  simp only [Two,l]

end

theorem second_pick (b : Base M A L) (n : Top w i) :
    Two M (insert i w) (second I K) x ↔ x.r i ≠ 0 ∧ Two M w (second I K) (M i) := by
  rw [peel b.upper n]
  have z : (second I K).r i = 0 := rfl
  simp only [z,ne_eq,not_true_eq_false,false_or]
  have d : Pure ((second I K).exit x i) := by
    constructor
    · simp [Col.exit,blend,second]
    intro j; simp [Col.exit,blend,second]
  refine and_congr_right fun v => ?_
  have y : ((second I K).exit x i).e ≠ 0 := by simp [Col.exit,blend,second,v]
  exact (show Two M w (M i) _ ↔ Two M w _ (M i) from ⟨Two.rev,Two.rev⟩).trans
    (pure_iff d y)

theorem Climb.normal (b : Base M A L) (m : Ordinary A x) (g : Climb M A x t) :
    Two M t (second I K) x := by
  induction g with
  | @stop x y =>
    have r : x.f ≠ 0 := fun k => (unreachable.mpr ⟨k,y⟩) m
    rw [two_empty]
    simp [second,r]
  | step h g ih =>
    exact (second_pick b ((g.track b.upper).top (b.upper.low _))).mpr
      ⟨h.2.1,ih (b.active _ h.1)⟩

theorem second_track (b : Base M A L) (m : w ⊆ A) (a : Two M w (second I K) x) :
    Track M A x w := by
  induction w using Finset.strongInductionOn generalizing x with
  | _ w ih =>
    by_cases n : w.Nonempty
    · obtain ⟨i,t,rfl,z⟩ := nonempty_last n
      obtain ⟨q,d⟩ := (second_pick b z).mp a
      exact .step (m (mem_insert_self _ _)) q z (ih _ (ssubset_insert z.out)
        ((subset_insert _ _).trans m) d)
    rw [not_nonempty_iff_eq_empty.mp n];exact .stop

end FastLDMI.Arms.Dag
