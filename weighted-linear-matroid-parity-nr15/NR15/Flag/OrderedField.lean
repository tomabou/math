import NR15.Flag.OrderedPopulation
import NR15.Flag.GateField

/-! In a genuine star all off-stem coordinates occur in the linear
span of its child columns. The side choice includes every coordinate
outside these off-stem coordinates, including the heavy stem. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}
  {C : Type} {o : C → z.Tops} {v : C → Fin N → F}
  {labels : C → Finset L} {pay : L → ℤ} {own : z.Tops → Set L}

open Pf.Tag.Setting Submodule
variable {S J : Type} {small : S → C} {large : J → C} {heavy : z.Tops}
  (odd : ∀ i, s i % 2 = 1)
  (forgetful : (fun i => forget (q i)) = z.parts)
  (g : Deck q {i | z.boss i = k} o z.hubs.hub v)
  (cut : Heavy.Split o heavy small large)

def grove (R : Hubs D H) (k : H) := {i | R.ofAxis i = k}
def stems (z : Layer R p s h P) (heavy : z.Tops) :=
  {i | z.hubs.ofAxis i = heavy ∧ i ≠ z.hubs.hub heavy}

include odd forgetful g cut in
theorem loaded [Fintype C] (e : z.boss heavy = k) :
    ∀ i ∈ stems z heavy, axis F i ∈ span F (Set.range (v ∘ large)) := by
  intro i a
  obtain ⟨m,n⟩ := a
  have u : span F (tightSet (z.parts heavy)) ≤
      (span F (Set.range (v ∘ large))).comap (response (coord F (z.hubs.hub heavy))) := by
    apply span_le.mpr
    rintro x ⟨w,b,y,r⟩
    rw [← forgetful] at r
    obtain ⟨l,h⟩ := r
    exact g.generated cut e ⟨w,b,y,h⟩
  rw [(realizes (z.loaded.shape odd) heavy).span] at u
  have h := u (subset_span (show basisElt F i * basisElt F (z.hubs.hub heavy) ∈
      Wedge.stars F (z.hubs.hub heavy) {i | z.hubs.ofAxis i = heavy} from
      Or.inr ⟨i,m,n,rfl⟩))
  rw [Submodule.mem_comap,basisElt,basisElt,response_pair] at h
  simpa [coord,axis,n,Ne.symm n] using h

include odd forgetful g cut in
theorem segment [Fintype C] [Fintype L] (e : z.boss heavy = k) (t : ∀ i, mono s (v i))
    (r : LinearIndependent F (v ∘ large)) :
    Segment (o ∘ small) z.hubs.hub (v ∘ small) (z.hubs.hub heavy) (v ∘ large)
      s (grove R k) (stems z heavy) := by
  have part (i : Fin N) (u : z.boss (z.hubs.ofAxis i) = k) : i ∈ grove R k :=
    (z.belongs i).symm.trans u
  have off (i : Fin N) (c : C) (a : o c ≠ heavy) (m : z.hubs.ofAxis i = o c) :
      i ∈ grove R k \ stems z heavy :=
    ⟨part _ ((congrArg z.boss m).trans (g.inside c)),fun q => a (m.symm.trans q.1)⟩
  have loc (i : Fin N) (c : C) (m : v c i ≠ 0) : z.hubs.ofAxis i = o c :=
    by_contradiction fun n => m (childAt odd forgetful g c n)
  refine ⟨?_,?_,?_,?_,?_,fun i => t _,fun i => t _,r⟩
  · exact fun _ a => part _ ((congrArg z.boss a.1).trans e)
  · exact ⟨part _ ((congrArg z.boss (z.hubs.own heavy)).trans e),fun a => a.2 rfl⟩
  · exact fun i => off _ _ (cut.small i) (z.hubs.own _)
  · exact fun i => zone_iff.mpr fun a q => off _ _ (cut.small i) (loc _ _ q)
  intro i
  apply zone_iff.mpr
  intro a q
  refine ⟨(loc _ _ q).trans (cut.large i),?_⟩
  rintro b
  have f := g.free (large i)
  rw [cut.large] at f
  rw [b] at q
  exact q f

end NR15.Flag.Ordered
