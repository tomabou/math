import NR15.Root.BayPlan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Bay
open NR53 NR15.Run NR15.Root.Hollow Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {p : ℕ → I} {f v : ℕ → I → F} {D Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q : Finset I} {i j k : ℕ} {l m : I} {α β : Bool}
    {x y z g : I → F}

variable (w : Plan K P V D p f t) (q : Chosen K P V D Y)


include w in
theorem Plan.norm (m : i ∈ P) : f i (p i) = 1 := by
  have z := (w.endAt i m).norm
  rwa [dot_axis] at z

include w q

theorem Plan.away (n : i ∈ P) (m : j ∈ P) (e : i ≠ j) : Disjoint (Y i) (Y j) :=
  (w.dis _ n _ m e).mono (q.sub i n) (q.sub j m)

theorem Plan.leave (n : i ∈ P) (α : Bool) : t α ∉ Y i :=
  fun m => w.exterior _ n _ (q.sub _ n m)

theorem Plan.input_sub (j : Transit.Probes P V) : inputs P V Y t j ⊆ whole P Y t := by
  cases j with
  | inl j => exact sub_whole (mem_inter.mp j.property).1
  | inr α => exact singleton_subset_iff.mpr (mem_aux _ _)

theorem Plan.apart :
    Pairwise (fun i j => Disjoint (inputs P V Y t i) (inputs P V Y t j)) := by
  rintro (i|α) (j|β) e
  · exact w.away q (mem_inter.mp i.property).1 (mem_inter.mp j.property).1
      (fun r => e (congrArg Sum.inl (Subtype.ext r)))
  · exact disjoint_singleton_right.mpr (w.leave q (mem_inter.mp i.property).1 _)
  · exact disjoint_singleton_left.mpr (w.leave q (mem_inter.mp j.property).1 _)
  exact disjoint_singleton.mpr fun r => e (congrArg Sum.inr (w.unique r))

theorem Plan.own (j : Transit.Probes P V) (m : Unseen (inputs P V Y t j) (sense P V f j) x) :
    mark (stamp P Y f) x = 0 := by
  ext i
  cases j with
  | inl j =>
    by_cases a : i.val = j.val
    · change Unseen (Y j.val) (f j.val) x at m
      rw [Hollow.mark,stamp,a,trim_fst m.1,m.2]; rfl
    exact zero_disjoint (trim_on _ _) m.1 (w.away q i.property (mem_inter.mp j.property).1 a)
  | inr α =>
    exact zero_disjoint (trim_on _ _) m.1 (disjoint_singleton_right.mpr (w.leave q i.property α))

omit w q in
theorem part (n : i ∈ P) (u : mark (stamp P Y f) x = 0) :
    f i ⬝ᵥ trim (Y i) x = 0 := by
  have t := congrFun u ⟨i,n⟩
  change trim (Y i) (f i) ⬝ᵥ x = 0 at t
  rwa [← trim_snd (trim_on _ _) x,trim_fst (trim_on _ _)] at t

theorem Plan.lone (n : i ∈ P \ V) (u : mark (stamp P Y f) x = 0) : x (p i) = 0 := by
  have t := congrFun u ⟨i,(mem_sdiff.mp n).1⟩
  change trim (Y i) (f i) ⬝ᵥ x = 0 at t
  rw [q.source _ n,w.source _ n,dotProduct,sum_eq_single_of_mem (p i) (mem_univ _),
    trim_in (mem_singleton_self _),w.norm (mem_sdiff.mp n).1,one_mul] at t
  · exact t
  intro k _ l
  rw [trim_on _ _ _ (by simpa using l),zero_mul]

end NR15.Root.Bay
