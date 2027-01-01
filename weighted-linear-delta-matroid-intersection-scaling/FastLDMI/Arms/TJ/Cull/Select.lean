import FastLDMI.Arms.TJ.Cull.Model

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

variable {H₀ H₁ : (I → K) → Prop} {b₀ : List Bool} {v : Label I K}

structure Matching (H : (I → K) → Prop) (l : List (Label I K)) (b : List Bool) : Prop where
  size : l.length = b.length
  start : ∀ n, b[n]? = some true ↔ ∃ ρ, H ρ ∧ First (tests ρ l) n

def select : List (Label I K) → List Bool → List (Label I K)
  | x::l,true::b => x :: select l b
  | _::l,false::b => select l b
  | _,_ => []

structure Selection (H : (I → K) → Prop) (l r : List (Label I K)) : Prop where
  sub : r.Sublist l
  quiet : ∀ ρ, H ρ → (QuietList ρ r ↔ QuietList ρ l)
  first : ∀ ρ, H ρ → ∀ v, Leading ρ v r → Leading ρ v l
  use : ∀ a v b, r = a ++ v :: b → ∃ ρ, H ρ ∧ QuietList ρ a ∧ v.2.f.val ρ ≠ 0

theorem quiet_cons : QuietList ρ (v::l) ↔ v.2.f.val ρ = 0 ∧ QuietList ρ l := by
  simp [QuietList]

theorem Selection.skip
    (e : Selection (fun ρ => H₀ ρ ∧ v.2.f.val ρ = 0) l r)
    (z : ∀ ρ, H₀ ρ → v.2.f.val ρ = 0) :
    Selection H₀ (v::l) r := by
  refine ⟨.cons _ e.sub,?_,?_,?_⟩
  · intro ρ m
    rw [quiet_cons,e.quiet ρ ⟨m,z ρ m⟩,and_iff_right (z ρ m)]
  · exact fun ρ m x p => .skip (z ρ m) (e.first _ ⟨m,z ρ m⟩ x p)
  intro a x b c
  obtain ⟨ρ,h,g,k⟩ := e.use _ _ _ c
  exact ⟨ρ,h.1,g,k⟩

theorem Selection.cons
    (e : Selection (fun ρ => H₀ ρ ∧ v.2.f.val ρ = 0) l r)
    (z : ∃ ρ, H₀ ρ ∧ v.2.f.val ρ ≠ 0) :
    Selection H₀ (v::l) (v::r) := by
  refine ⟨.cons₂ _ e.sub,?_,?_,?_⟩
  · intro ρ m
    rw [quiet_cons,quiet_cons]
    exact and_congr_right fun y => e.quiet _ ⟨m,y⟩
  · intro ρ h x q
    cases q with
    | head u => exact .head u
    | skip y j => exact .skip y (e.first _ ⟨h,y⟩ _ j)
  rintro (_|⟨a,L⟩) x b c
  · obtain ⟨rfl,_⟩ := List.cons.inj c
    obtain ⟨ρ,h,n⟩ := z
    exact ⟨ρ,h,by simp [QuietList],n⟩
  obtain ⟨rfl,k⟩ := List.cons.inj c
  obtain ⟨ρ,h,g,k⟩ := e.use L _ b k
  exact ⟨ρ,h.1,quiet_cons.mpr ⟨h.2,g⟩,k⟩

theorem Matching.selects (e : Matching H₀ l b₀) : Selection H₀ l (select l b₀) := by
  induction l generalizing H₀ b₀ with
  | nil =>
    change Selection H₀ [] []
    refine ⟨.slnil,fun _ _ => Iff.rfl,fun _ _ _ => id,?_⟩
    simp
  | cons x l ih =>
    cases b₀ with
    | nil => have z := e.size;simp at z
    | cons b bs =>
      have f := ih (b₀:=bs) (H₀:=fun ρ => H₀ ρ ∧ x.2.f.val ρ = 0) ⟨
        Nat.succ.inj e.size,by
          intro n
          rw [←List.getElem?_cons_succ (a:=b),e.start]
          simp [tests,First,and_assoc]⟩
      have z := e.start 0
      simp [tests,First] at z
      cases b with
      | true => exact f.cons (z.mp rfl)
      | false => exact f.skip (fun ρ h => Classical.byContradiction fun n =>
          Bool.false_ne_true (z.mpr ⟨ρ,h,n⟩))

end Cull

end
end FastLDMI.Arms.TJ
