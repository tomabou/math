import FastLDMI.Arms.TJ.Cull.Basic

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

variable {tag : I × I} {z : Option I} {r₀ : Trail.Flags K}
namespace Pay

def scan (M : I → Symbol I K) (A : Finset I) (k : I) : List I → Measured (Option I)
  | [] => ⟨none,steps [.read,.jump,.write]⟩
  | j::t =>
    let z := scan M A k t
    ⟨if j ∈ A ∧ (M k).r j ≠ 0 then some j else z.result,
      z.time+steps [
        .read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,
        .jump,.write]⟩

theorem scan_good (M : I → Symbol I K) (A : Finset I) (k : I) (t : List I) :
    (scan M A k t).time ≤ 12*t.length+3 ∧
    ((scan M A k t).result = none → ∀ j ∈ t, j ∈ A → (M k).r j = 0) ∧
    (∀ j, (scan M A k t).result = some j → j ∈ A ∧ (M k).r j ≠ 0) := by
  induction t with
  | nil => exact ⟨le_rfl,by simp [scan]⟩
  | cons j t ih =>
    rw [scan]
    refine ⟨?_,?_⟩
    · change (scan M A k t).time + 12 ≤ _
      rw [List.length_cons];omega
    by_cases e : j ∈ A ∧ (M k).r j ≠ 0
    · simp [e]
    simp only [if_neg e,List.forall_mem_cons]
    refine ⟨fun m => ⟨?_,ih.2.1 m⟩,ih.2.2⟩
    exact fun n => not_ne_iff.mp (fun d => e ⟨n,d⟩)

theorem scan_paid (o : Order I) (M : I → Symbol I K) (A : Finset I) (k : I) :
    (scan M A k o.axis.indices).time ≤ 12*Fintype.card I+3 := by
  rw [← o.axis.length_eq]
  exact (scan_good M A k _).1

theorem denominator (p : Paint (view M 0) A L φ) (y : k ∈ A) (o : Order I) :
    Denominator M A k (scan M A k o.axis.indices).result := by
  have v := (scan_good M A k o.axis.indices).2
  cases h : (scan M A k o.axis.indices).result with
  | none =>
    refine ⟨?_,fun _ q => by cases q⟩
    exact (p.active _ y).resolve_right
      (fun ⟨j,m,n⟩ => n (v.1 h j (o.axis.contains _) m))
  | some j =>
    obtain ⟨u,b⟩ := v.2 _ h
    exact ⟨b,fun _ g => (Option.some.inj g) ▸ u⟩

end Pay

end Cull

end
end FastLDMI.Arms.TJ
