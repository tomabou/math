import FastLDMI.Arms.TJ.Cull.Encoded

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

structure Model (M : I → Symbol I K) (A : Finset I) (φ : I → I)
    (P : Script I K) (X : Symbol I K) (j b : I) (Z : Finset I)
    (l₀ : Trail I K) : Prop where
  parsed : Encoded M A φ P j X.e.size b l₀
  exact : Models P X.e j b l₀
  used : l₀.reads ⊆ Z
  fresh : l₀.Fresh

theorem Model.enlarge (u : Model M A φ P X j b U l₀) (h : U ⊆ Z) :
    Model M A φ P X j b Z l₀ :=
  ⟨u.parsed,u.exact,u.used.trans h,u.fresh⟩

theorem Model.tap (q : Model M A φ P X j b U l₀)
    (v : Direct M) (h : i ∉ A) (e : i ∉ U) (Y : Symbol I K) :
    Model M A φ (.fork (.add i (.lift A Y (.say (M i).e))) P)
      X j b (insert i U) (.tap i l₀) := by
  refine ⟨Cull.tap h q.parsed Y,?_,insert_subset_insert _ q.used,
    fun p => e (q.used p),q.fresh⟩
  intro ρ
  simp only [Trail.run,fire,q.exact ρ, List.singleton_append,v i,Term.val]

theorem finish (q : Thin M A Y (M j) L J P) (v : Direct M)
    (u : (if Y.e.size = X.e.size then 0 else negB Y.e) = α)
    (a : ∀ ρ, Y.e.val ρ = 0 ↔ X.e.val ρ = α*ρ j) (φ : I → I) :
    ∃ t, Model M A φ P X j j (L \ J) t := by
  induction q with
  | @done L k =>
    refine ⟨.last α,⟨?_,?_,?_⟩,?_,empty_subset _,trivial⟩
    · rw [parse]
      simp only [(measured _).1,u]
    · rw [parse]
      change (length Y.e).time+17 ≤ _
      have h := (measured Y.e).2
      simp only [Script.size];omega
    · simp [Trail.nodes,Script.size]
    intro ρ
    simp only [Trail.run,fire,ne_eq,a ρ]
  | @step L J P i k q ih =>
    obtain ⟨t,r⟩ := ih
    obtain ⟨h,m⟩ := mem_sdiff.mp k.1
    have z : i ∉ L.erase i \ J := fun t => notMem_erase _ _ (mem_sdiff.mp t).1
    refine ⟨_,(r.tap v m z _).enlarge ?_⟩
    exact insert_subset (mem_sdiff.mpr ⟨h,fun f => notMem_erase _ _ (q.subset f)⟩)
      (sdiff_subset_sdiff (erase_subset _ _) Subset.rfl)

theorem dense (v : Direct M) (u : (M j).f ≠ 0) (φ : I → I) (A : Finset I) (X : Symbol I K) :
    ∃ t, Model M A φ (.say (X.minor (M j))) X j j Z t := by
  refine ⟨.last (X.f/(M j).f),⟨?_,?_,?_⟩,?_,empty_subset _,trivial⟩
  · rw [parse];simp [Symbol.minor,coeff]
  · rw [parse];change 12 ≤ _
    simp only [Script.size];omega
  · simp [Trail.nodes,Script.size]
  intro ρ
  have a : (X.minor (M j)).val ρ = 0 ↔ X.e.val ρ = X.f / (M j).f * ρ j := by
    rw [Symbol.minor_val]
    change X.f * (M j).e.val ρ - (M j).f * X.e.val ρ = 0 ↔ _
    rw [v,Term.val,div_mul_eq_mul_div,eq_div_iff u,sub_eq_zero,mul_comm (M j).f]
    exact eq_comm
  simp only [Trail.run,fire,ne_eq,a]

end Cull

end
end FastLDMI.Arms.TJ
