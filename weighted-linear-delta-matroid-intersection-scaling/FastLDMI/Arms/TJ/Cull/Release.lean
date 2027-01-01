import FastLDMI.Arms.TJ.Cull.Focus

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

variable {x y u : K} {g : Bool} {tag : I × I}

namespace Pattern

def remain (Ω U : Finset I) (k : I) (g : Bool) :=
  Ω.filter (fun i => if i = k then g = true else i ∈ U)

theorem pin (h : Allowed (remain R U k g) τ) : Can g (τ k) := by
  by_cases e : g = true
  · exact .inl e
  exact .inr (h _ (by simp [remain,e]))

theorem survivor (u : i ∈ R) (h : Allowed U ρ) (r : Can g (ρ k))
    (e : i ∉ remain R U k g) : ρ i = 0 := by
  by_cases y : i = k
  · subst i
    exact r.resolve_left (fun z => e (mem_filter.mpr ⟨u,by simp [z]⟩))
  apply h
  exact fun d => e (mem_filter.mpr ⟨u,by simp [y,d]⟩)

theorem patch (p : Pattern P a b k l₀) (u : a ∈ Z) (v : b ∈ Z)
    (r : l₀.reads ⊆ Z) (d : k ∈ Z) (e : ∀ i ∈ R, i ∈ Z → i = k)
    (h : Allowed (remain R U k (chosen U a b l₀).free) τ) :
    ∃ ρ, Allowed U ρ ∧ P.Silent ρ ∧ ∀ i ∈ R, ρ i = τ i := by
  obtain ⟨η,m,l,j⟩ := p.make (pin h)
  refine ⟨fuse Z η τ,?_,?_,?_⟩
  · intro i n
    by_cases q : i ∈ Z
    · exact (if_pos q).trans (m _ n)
    have y : i ≠ k := fun f => q (f.symm ▸ d)
    exact (if_neg q).trans (h _ (by simp [remain,y,n]))
  · rw [←Script.quiet (marks:=[]) (tag:=(a,b))]
    exact ((p.access u v r).transfer (ρ:=η)
      (fun _ n => (if_pos n).symm)).mp (Script.quiet.mpr l)
  intro i y
  by_cases n : i ∈ Z
  · rw [e i y n]
    exact (if_pos d).trans j
  exact if_neg n

end Pattern

end Cull

end
end FastLDMI.Arms.TJ
