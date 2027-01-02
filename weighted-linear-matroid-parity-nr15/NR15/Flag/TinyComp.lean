import NR15.Flag.TinySingle

/-! Completeness at a two-axis node forces a nonzero response
along the sole available off-stem axis. -/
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


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


namespace Duplex
variable {j : Fin N} {d : L} {Y : Channel F (Fin N)} {B : Finset L}
    [Fintype U] (c : Calendar A τ f pay s R p h P T Q)
    (u : Safe Q T) (m : k ∈ T) (a : Paired R k i) (w : τ.name i = f d)


include c a in
theorem aim : ∃ B Y, applyAt (Q k) B Y ∧ response (coord F (R.hub k)) Y i ≠ 0 := by
  by_contra! n
  have v := c.data.saved.shape c.data.odd
  have u : span F (tightSet (P k)) ≤
      LinearMap.ker ((coord F i).comp (response (coord F (R.hub k)))) := by
    apply span_le.mpr
    rintro Y ⟨w,t,y,l⟩
    rw [← c.labels.1.forgetful] at l
    obtain ⟨_,z⟩ := l
    exact n _ _ ⟨w,t,y,z⟩
  rw [(realizes v k).span] at u
  have h := u (subset_span (show basisElt F i * basisElt F (R.hub k) ∈
      Wedge.stars F (R.hub k) {i | R.ofAxis i = k} from Or.inr ⟨i,a.own,a.diff,rfl⟩))
  rw [LinearMap.mem_ker,LinearMap.comp_apply,basisElt,basisElt,response_pair] at h
  simp [coord,axis,Ne.symm a.diff] at h

include c a in
theorem scalar (r : applyAt (Q k) B Y) :
    response (coord F (R.hub k)) Y =
    response (coord F (R.hub k)) Y i • axis F i := by
  obtain ⟨_,_,_,z⟩ := r
  funext j
  by_cases e : j = i
  · simp [axis,e]
  have v : response (coord F (R.hub k)) Y j = 0 := by
    by_cases x : j = R.hub k
    · subst j
      exact response_zero _
    exact Pf.Tag.Setting.outsideStar (i:=j) (realizes (c.data.saved.shape c.data.odd) k)
      (fun t => e (a.only j t x)) x (Real c.labels.1.forgetful z)
  simp [v,axis,e]

include c a u m w in
theorem mark : ∃ t : F, t ≠ 0 ∧
    applyAt (Q k) {d} (t • spoke F (R.hub k) (axis F i)) := by
  obtain ⟨B,Y,r,g⟩ := aim c a
  have v := c.sound u
  rcases single c m a w r with q|q
  · subst B
    rw [v.blank k m _ r] at g
    simp [response] at g
  subst B
  have z := spoke_eq _ (v.fixed _ m _ _ r)
    (v.safe _ m _ (singleton_ne_empty _) _ r)
  rw [scalar c a r,map_smul] at z
  exact ⟨_,g,z.symm ▸ r⟩

end Duplex
end NR15.Flag.Ordered
