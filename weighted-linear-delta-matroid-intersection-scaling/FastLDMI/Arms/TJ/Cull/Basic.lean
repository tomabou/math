import FastLDMI.Arms.TJ.Cull.Merge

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
def plain (A J : Finset I) (φ : I → I) (U : Finset I) (r : List (Label I K)) : Reply I K :=
  ⟨r,live A J φ ∩ U,fun _ => 1⟩

theorem plain_ok (p : Paint (view M 0) A L φ) (d : J ⊆ L)
    (y : Permit (live A L φ) l)
    (u : Selection (Allowed U) l r)
    (z : ∀ ρ, Allowed (live A J φ ∩ U) ρ → QuietList ρ l) :
    Result A L φ J φ U l (plain A J φ U r) := by
  refine ⟨⟨u.sub,u.quiet,u.first,u.use,inter_subset_left,?_,?_,?_⟩,
    ⟨p.fixed,union_subset_union Subset.rfl (sdiff_subset_sdiff d Subset.rfl),
      p.fixed,fun _ h => (mem_roots.mp (p.fixed _ h)).2⟩,y⟩
  · exact fun _ h _ i e n => h i (fun a => n (mem_inter.mpr ⟨e,a⟩))
  · intro ρ _ _ i h
    dsimp only [plain]
    rw [(mem_roots.mp h).2,one_mul]
  intro τ h
  have s : Allowed U τ := fun i m => h i (fun b => m (mem_inter.mp b).2)
  exact ⟨τ,s,(u.quiet τ s).mpr (z τ h),fun _ _ => rfl⟩

theorem base (p : Paint (view M 0) A L φ) (U : Finset I) :
    Result A L φ L φ U ([] : List (Label I K)) (plain A L φ U []) := by
  exact plain_ok p Subset.rfl (by simp [Permit])
    ⟨.slnil,fun _ _ => Iff.rfl,fun _ _ _ x => x,by simp⟩ (by simp [QuietList])

theorem test_one {v : Label I K} (d : v.2.f = .read i) (U : Finset I) :
    Matching (Allowed U) [v] [decide (i ∈ U)] := by
  refine ⟨rfl,?_⟩
  rintro (_|n)
  · simp only [tests,First,List.map_cons,List.getElem?_cons_zero,Option.some.injEq,
      decide_eq_true_eq,d,Term.val]
    constructor
    · intro h
      exact ⟨_,override (x:=1) (i:=i) (unit_ok U K) (.inl (decide_eq_true h)),
        by rw [Function.update_self];exact one_ne_zero⟩
    rintro ⟨ρ,m,e⟩
    exact Classical.byContradiction fun u => e (m _ u)
  simp [tests,First]

theorem single {v : Label I K} (p : Paint (view M 0) A L φ) (m : i ∈ L) (n : i ∉ A)
    (d : v.2.f = .read i) (U : Finset I) :
    Result A L φ (L.erase i) φ U [v]
      (plain A (L.erase i) φ U (select [v] [decide (i ∈ U)])) := by
  refine plain_ok p (erase_subset _ _) ?_ (test_one d U).selects ?_
  · intro ρ η h v' m'
    rw [List.mem_singleton.mp m',d,Term.val,Term.val,h i (mem_union_right _ (mem_sdiff.mpr ⟨m,n⟩))]
  intro ρ h u y
  rw [List.mem_singleton.mp y,d,Term.val]
  apply h
  simp [live,n]

end Cull

end
end FastLDMI.Arms.TJ
