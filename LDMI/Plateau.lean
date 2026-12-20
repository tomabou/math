import LDMI.Level

/-! Consequences of equality that do not require the two searches to
use the same growth order. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k h b : V} {t T : Wood V} {A B : Stop I z}
set_option linter.unusedSectionVars false

structure Plateau (A B : Stop I z) : Prop where
  next : Follows A B
  eq : A.potential = B.potential

namespace Plateau
variable (p : Plateau A B)
include p

theorem result : ∃ t, t.guide = A.t.guide ∧ Level I A.next t B.r B.t := by
  obtain ⟨u,t,q,g,h⟩ := p.next.level p.eq
  exact ⟨t,h,q.level g u⟩

theorem same : B.r = {A.next with A := B.r.A} := by
  obtain ⟨_,_,m⟩ := p.result; exact m.same
theorem guide : B.t.guide = A.t.guide := by
  obtain ⟨_,g,m⟩ := p.result; exact m.guide.trans g
theorem clear : Cleared B.r B.t := by
  obtain ⟨_,_,m⟩ := p.result; exact m.clear
theorem edits : Edits I A.next B.r.A B.t.fwd := by
  obtain ⟨_,_,m⟩ := p.result; exact m.edits
theorem dual : B.r.d = A.next.d := by rw [p.same]
theorem inside : B.r.d.inside = A.r.d.inside := by rw [p.dual]; rfl
theorem top : z.top B.r = z.top A.r := by rw [p.same]; cases z <;> rfl
theorem room : z.room B.r I.f = z.room A.r I.f := by rw [p.same]; cases z <;> rfl
theorem roots : B.t.roots = A.t.roots := by
  rw [A.halt.roots_eq,B.halt.roots_eq,p.same]; cases z <;> rfl

theorem orientations (k : V) :
    (k ∈ B.t.fwd ↔ k ∈ A.t.fwd) ∧ (k ∈ B.t.rev ↔ k ∈ A.t.rev) ∧
    (k ∈ B.t.seen ↔ k ∈ A.t.seen) := by
  have v : k ∈ A.t.rev → k ∈ A.t.seen := fun h => A.halt.rev h
  have w : k ∈ B.t.rev → k ∈ B.t.seen := fun h => B.halt.rev h
  by_cases hk : k ∈ z.top A.r
  · have eq := p.next.score_eq p.eq (z.top_sub _ hk)
    rw [A.top_score hk,B.top_score (by rwa [p.top])] at eq
    split_ifs at eq <;> grind
  have r0 : k ∉ z.top B.r := by rwa [p.top]
  have av : k ∉ A.t.seen := fun e => hk (A.halt.seen e)
  have bv : k ∉ B.t.seen := fun e => r0 (B.halt.seen e)
  grind

theorem forward : B.t.fwd = A.t.fwd := by ext k; exact (p.orientations k).1
theorem rev : B.t.rev = A.t.rev := by ext k; exact (p.orientations k).2.1
theorem seen : B.t.seen = A.t.seen := by ext k; exact (p.orientations k).2.2
theorem nodes : B.t.nodes = A.t.nodes := by rw [Wood.nodes,Wood.nodes,p.roots,p.seen]
theorem area (k : V) : B.t.area B.r.d k = A.t.area A.r.d k := by
  simp only [Wood.area,p.seen,Dual.bag,p.inside]
theorem bucket (k : V) : B.t.bucket k = A.t.bucket k := by
  simp only [Wood.bucket,Wood.output,p.forward,p.guide]
theorem active : A.t.active ⊆ B.t.active := by
  intro i hi
  exact B.halt.active (k := A.t.own i) (by rw [p.nodes]; exact A.halt.reach hi)
    (by rw [p.bucket]; exact A.halt.key hi)

theorem owner (hi : i ∈ A.t.active) : B.t.own i = A.t.own i :=
  B.halt.owner (by rw [p.nodes]; exact A.halt.reach hi)
    (by rw [p.area]; exact A.halt.home hi)

theorem fresh (n : ¬ A.t.visited A.r.d i) : ¬ B.t.visited B.r.d i := by
  intro m
  exact n (A.halt.visited (p.nodes ▸ m.1) ((p.area _).symm ▸ m.2))

theorem contact (hi : i ∈ A.t.active) (hj : j ∈ A.t.active)
    (ne : A.t.own i ≠ A.t.own j) : ¬A.next.d.Tight B.r.A i j := by
  rw [← p.dual]
  exact fun e => B.halt.no_contact _ _ ⟨p.active hi,p.active hj,
    by rwa [p.owner hi,p.owner hj],e⟩

theorem reach (hi : i ∈ A.t.active) (hj : j ∈ z.room A.r I.f)
    (n : ¬A.t.visited A.r.d j) : ¬A.next.d.Tight B.r.A i j := by
  rw [← p.dual]
  exact fun e => B.halt.no_growth _ _ ⟨p.active hi,by rwa [p.room],p.fresh n,e⟩

theorem rev_pos (hk : k ∈ A.t.rev) : A.δ < A.r.d.q k := by
  have pos := B.halt.pos_rev (k := k) (by rwa [p.rev])
  rw [p.dual,Stop.next,A.halt.moving_label (A.halt.label (A.halt.rev hk)),Wood.swing,
    if_pos (A.halt.rev hk),if_pos hk,← sub_eq_add_neg] at pos
  exact sub_pos.mp pos

theorem inner_pos (m : z = .inner k) : A.δ < A.r.d.q k := by
  have e := p.next.1
  subst z
  change 0 < A.next.d.q k at e
  rw [Stop.next,A.halt.parent_price rfl] at e
  exact sub_pos.mp e

end Plateau
end LDMI
