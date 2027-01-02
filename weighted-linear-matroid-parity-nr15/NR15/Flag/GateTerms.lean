import NR15.Flag.GateOwner

/-! Restriction and degree accounting on the actual side word. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j : J} {x y z : N → F} {b : F}

open NR53.Wedge.Recover NR15.Root.Tags NR15.Tier.Tree.Heavy
variable {D S : Type} [DecidableEq D] [Fintype S]
  {Q : H → Tagged F N D} {m : H} {T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ}
  {X Y : Channel F N} {B : Finset D}
  {small : S → C} {large : J → C} {price : C → ℤ}

theorem sides (g : Split o m small large)
    (h : Covers Q T o (letter o stem v) price) :
    Covers Q (T \ {m}) (o ∘ small) (letter (o ∘ small) stem (v ∘ small)) (price ∘ small) := by
  intro i a B Y q
  apply Submodule.span_mono _ (h i a.1 B Y q)
  rintro X (w|⟨j,e,x,rfl⟩)
  · exact Or.inl w
  obtain ⟨j,rfl⟩ := (g.full j).resolve_right fun ⟨j,d⟩ =>
    a.2 (show i = m from e.symm.trans ((congrArg o d.symm).trans (g.large j)))
  exact Or.inr ⟨j,e,x,rfl⟩

def marks [Fintype H] (T : Set H) (own : H → Set D) (B : Finset D) (m : H) :=
  univ.filter (fun i => i ∈ T \ {m} ∧ markedOn own B i)

theorem fromRuns {d : ℤ} {M : Finset H}
    (u : Y ∈ Submodule.span F (runs o (letter o stem v) price (↑M) d)) :
    Y ∈ Submodule.span F (terms o stem v M.card) := by
  apply Submodule.span_mono _ u
  rintro _ ⟨l,h,p,_,rfl⟩
  refine ⟨fromList o l h,?_,(product_list o stem v l h).symm⟩
  have sub : (l.map o).toFinset ⊆ M := by
    intro i e
    obtain ⟨j,g,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
    exact p _ g
  have x := card_le_card sub
  rw [List.toFinset_card_of_nodup h,List.length_map] at x
  change l.toFinset.card ≤ M.card
  rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ h)]
  exact x

theorem fromUse [Fintype H] {A : Finset D}
    (g : Split o m small large)
    (h : Covers Q T o (letter o stem v) price)
    (sound : Sound Q R stem) (acct : Account Q R pay own) (sub : T ⊆ R)
    (q : Use Q (T \ {m}) B w b X Y)
    (i : B ⊆ A) :
    Y ∈ Submodule.span F (terms (o ∘ small) stem (v ∘ small) (marks T own A m).card) := by
  have e : ∀ n ∈ T \ {m}, ∀ l ∈ B, l ∈ own n → n ∈ (marks T own A m : Set H) :=
    fun n k l u z => mem_filter.mpr ⟨mem_univ _,k,⟨l,i u,z⟩⟩
  obtain ⟨_,_,_,y⟩ := trim sound acct q (Set.sdiff_subset.trans sub) e
  exact fromRuns ((sides g h).expand (fun _ a => (mem_filter.mp a).2.1) y)

end NR15.Flag.Pf.Tag.Setting
