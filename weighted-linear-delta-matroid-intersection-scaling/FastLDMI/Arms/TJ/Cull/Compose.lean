import FastLDMI.Arms.TJ.Cull.Permit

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

theorem drop_row (p : Result A L φ J ψ U l x) (h : Allowed U ρ)
    (z : QuietList ρ x.keep) :
    ∃ η, Allowed x.free η ∧ ∀ i ∈ live A J ψ, ρ i = η i := by
  refine ⟨fuse (live A J ψ) ρ 0,?_,fun _ m => (if_pos m).symm⟩
  intro i m
  by_cases e : i ∈ live A J ψ
  · exact (if_pos e).trans (p.zero ρ h z _ e m)
  exact if_neg e

theorem prepend (h : QuietList ρ l) (e : Leading ρ v r) : Leading ρ v (l ++ r) := by
  induction l with
  | nil => exact e
  | cons x l ih => exact .skip (quiet_cons.mp h).1 (ih (quiet_cons.mp h).2)

def combine (ψ : I → I) (x y : Reply I K) : Reply I K :=
  ⟨x.keep ++ y.keep, y.free, fun i => x.ratio i * y.ratio (ψ i)⟩

theorem feed (p : Result A L φ J ψ U l x) (q : Result A J ψ R ξ x.free r y)
    (h : Allowed U ρ) (z : QuietList ρ x.keep) :
    ∃ η, Allowed x.free η ∧ (∀ i ∈ live A J ψ, ρ i = η i) ∧
      (QuietList ρ y.keep ↔ QuietList η y.keep) := by
  obtain ⟨η,m,g⟩ := p.drop_row h z
  exact ⟨η,m,g,(q.access.shrink q.sub).transfer g⟩

theorem later (p : Result A L φ J ψ U l x) (q : Result A J ψ R ξ x.free r y)
    {t l' : List (Label I K)} (b : y.keep = t ++ v::l') :
    ∃ ρ, Allowed U ρ ∧ QuietList ρ (x.keep ++ t) ∧ v.2.f.val ρ ≠ 0 := by
  obtain ⟨η,h,g,e⟩ := q.use _ _ _ b
  obtain ⟨ρ,m,z,u⟩ := p.lift _ h
  have d := q.access.shrink q.sub
  rw [b] at d
  refine ⟨ρ,m,quiet_append.mpr ⟨z,((d.shrink (List.sublist_append_left ..)).transfer u).mpr g⟩,?_⟩
  exact mt (d _ _ u v (List.mem_append_right _ (.head _))).mp e

end Result

end Cull

end
end FastLDMI.Arms.TJ
