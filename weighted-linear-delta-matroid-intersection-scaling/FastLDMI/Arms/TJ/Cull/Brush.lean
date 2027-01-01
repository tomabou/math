import FastLDMI.Arms.TJ.Cull.Cascade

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
theorem assign (p : Paint (view M 0) A L φ) (v : Direct M) (ρ : I → K) :
    ∃ η, Paint (view M η) A L φ ∧ ∀ i ∈ live A L φ, ρ i = η i := by
  have choice (i) : ∃ r : K, i ∈ A →
      (M i).f = r * (M (φ i)).f ∧
      ∀ j ∈ L \ color A φ (φ i), (M i).r j = r * (M (φ i)).r j := by
    by_cases e : i ∈ A
    · obtain ⟨r,h,_,a⟩ := p.entry i e
      exact ⟨r,fun _ => ⟨h,a⟩⟩
    exact ⟨0,fun h => (e h).elim⟩
  choose r b using choice
  let η := fun i => if i ∈ live A L φ then ρ i else r i * ρ (φ i)
  have y (i) (e : i ∈ live A L φ) : ρ i = η i := (if_pos e).symm
  refine ⟨η,⟨⟨p.upper,p.sub,p.active,p.special⟩,p.fixed,p.earlier,?_⟩,y⟩
  intro i e
  by_cases z : i ∈ live A L φ
  · rw [(mem_roots.mp ((mem_union.mp z).resolve_right
      (fun h => (mem_sdiff.mp h).2 e))).2]
    exact Ratio.refl _ _
  refine ⟨r i,(b i e).1,?_,(b i e).2⟩
  simp only [view,Symbol.atRow,v _,Term.val,←y _ (mem_union_left _ (p.fixed _ e))]
  exact if_neg z

def coord (M : I → Symbol I K) : Option I → I → K
  | none,i => (M i).f
  | some j,i => (M i).r j

def byRoot (M : I → Symbol I K) (ψ : I → I) (k : I) (z : Option I) (i : I) :=
  if ψ i = k then coord M z i / coord M z k else 1

def Denominator (M : I → Symbol I K) (A : Finset I) (k : I) (z : Option I) :=
  coord M z k ≠ 0 ∧ ∀ j, z = some j → j ∈ A

theorem decode_ratio {z : Option I} (p : Paint (view M ρ) A J ψ)
    (q : Denominator M A k z) (v : Direct M) (m : i ∈ A)
    (h : ψ i = k ∨ ψ i = i) : ρ i = byRoot M ψ k z i * ρ (ψ i) := by
  unfold byRoot
  split
  next d =>
    obtain ⟨r,h,e,g⟩ := p.entry _ m
    rw [d] at h e g ⊢
    have l : coord M z i = r * coord M z k := by
      cases z with
      | none => exact h
      | some j =>
        have t := q.2 _ rfl
        exact g j (mem_sdiff.mpr ⟨p.sub t,fun a => q.1
          (p.upper k j (by rw [← (mem_color.mp a).2];exact p.earlier j t))⟩)
    rw [l,mul_div_cancel_right₀ _ q.1]
    simpa only [view,Symbol.atRow,v _,Term.val] using e
  next d => rw [h.resolve_left d,one_mul]

end Cull

end
end FastLDMI.Arms.TJ
