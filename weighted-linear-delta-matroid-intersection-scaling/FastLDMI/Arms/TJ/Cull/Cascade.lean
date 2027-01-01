import FastLDMI.Arms.TJ.Cull.Compose

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {x y : Reply I K} {v : Label I K}

namespace Result

theorem cascade (p : Result A L φ J ψ U l x) (q : Result A J ψ R ξ x.free r y) :
    Result A L φ R ξ U (l ++ r) (combine ψ x y) := by
  refine ⟨⟨p.sub.append q.sub,?_,?_,?_,q.mask,?_,?_,?_⟩,p.state.trans q.state,
    p.access.join q.access p.state.lives⟩
  · intro ρ h
    dsimp only [combine]
    rw [quiet_append,quiet_append,←p.quiet ρ h]
    apply and_congr_right
    intro z
    obtain ⟨η,k,u,w⟩ := p.feed q h z
    rw [w,q.quiet η k,q.access.transfer u]
  · intro ρ h v e
    rcases Leading.append (show Leading ρ v (x.keep ++ y.keep) from e) with a|⟨z,d⟩
    · exact (p.first ρ h _ a).extend
    obtain ⟨η,k,u,_⟩ := p.feed q h z
    exact prepend ((p.quiet ρ h).mp z) (q.access.leading (fun i g => (u i g).symm)
      (q.first η k _ ((q.access.shrink q.sub).leading u d)))
  · intro a v b e
    dsimp only [combine] at e
    rcases List.append_eq_append_iff.mp e with ⟨t,rfl,u⟩|⟨t,g,w⟩
    · exact p.later q u
    rcases List.cons_eq_append_iff.mp w with ⟨rfl,z⟩|⟨b,rfl,_⟩
    · rw [List.append_nil] at g
      rw [←g,←List.append_nil x.keep]
      exact p.later q (t:=[]) z
    exact p.use _ _ _ g
  · intro ρ h e i m n
    obtain ⟨z,d⟩ := quiet_append.mp (show QuietList ρ (x.keep ++ y.keep) from e)
    obtain ⟨η,k,u,w⟩ := p.feed q h z
    exact (u i (q.state.lives m)).trans (q.zero _ k (w.mp d) _ m n)
  · intro ρ h e i m
    obtain ⟨z,d⟩ := quiet_append.mp (show QuietList ρ (x.keep ++ y.keep) from e)
    obtain ⟨η,k,u,w⟩ := p.feed q h z
    have f := (mem_roots.mp m).1
    dsimp only [combine]
    rw [p.ratio _ h z _ m,u _ (mem_union_left _ (p.state.root i f)),
      q.ratio _ k (w.mp d) _ (p.state.root i f),q.state.follow i f,
      u _ (q.state.lives (mem_union_left _ (q.state.root i f))),mul_assoc]
  · intro τ h
    obtain ⟨η,k,u,w⟩ := q.lift _ h
    obtain ⟨ρ,m,z,d⟩ := p.lift _ k
    exact ⟨ρ,m,quiet_append.mpr ⟨z,((q.access.shrink q.sub).transfer d).mpr u⟩,
      fun _ e => (d _ (q.state.lives e)).trans (w _ e)⟩

end Result

end Cull

end
end FastLDMI.Arms.TJ
