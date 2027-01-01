import FastLDMI.Arms.TJ.Lane.Index

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Lane

variable {A I K : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I] [Field K]
    {a b : A} {i j k : I} {J : A → Board I K} {R : I → I → K}
    {ρ : I → K} {t w : Finset I}

variable {x y z : Idx A I} {S U : Finset (Idx A I)}
    {u : Col (Idx A I) K} {v : Col I K}

def push (A : Type) [LinearOrder A] (t : Finset I) : Finset (Idx A I) := t.image pos

def bundle (a : A) (t : Finset I) : Finset (Idx A I) := insert (src a) (push A t)

def pull (S : Finset (Idx A I)) := univ.filter (fun i => pos i ∈ S)

@[simp] theorem pos_push : pos i ∈ push A t ↔ i ∈ t := by simp [push]
@[simp] theorem src_push : src a ∉ push A t := by simp [push]
@[simp] theorem pos_bundle : pos i ∈ bundle a t ↔ i ∈ t := by simp [bundle]
@[simp] theorem src_bundle : src b ∈ bundle a t ↔ b = a := by simp [bundle]
@[simp] theorem mem_pull : i ∈ pull S ↔ pos i ∈ S := by simp [pull]
@[simp] theorem pull_bundle : pull (bundle a t) = t := by ext; simp

theorem bundle_of (e : ∀ b, src b ∈ S ↔ b = a) : S = bundle a (pull S) := by
  ext x
  induction x using Lane.cases with
  | u b => simp [e]
  | v i => simp

theorem beats (e : Beats (bundle a t) (bundle b w)) : Beats t w := by
  intro i n m
  obtain ⟨j,l,y,p⟩ := e (pos i) (pos_bundle.mpr n) (fun z => m (pos_bundle.mp z))
  rcases mem_insert.mp l with z|z
  · subst j; exact (p.asymm src_first).elim
  obtain ⟨j,k,rfl⟩ := mem_image.mp z
  exact ⟨_,k,fun l => y (pos_bundle.mpr l),pos_lt.mp p⟩

theorem priority (e : Beats (bundle a t) (bundle b t)) : b ≤ a := by
  by_contra p
  have y := lt_of_not_ge p
  obtain ⟨i,h,g,z⟩ := e (src b) (by simp) (by simp [y.ne'])
  rcases mem_insert.mp h with v|v
  · subst i;exact y.asymm (src_lt.mp z)
  exact g (mem_insert_of_mem v)

end Lane

end
end FastLDMI.Arms.TJ
