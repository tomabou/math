import NR15.Flag.OrderedRatedCalendar

/-! Leaves and idle children have no dictionary tie to resolve. -/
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
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

open TF
namespace Calendar
variable [Fintype U] {d : ↥(TF.Children z k) → Ledger F N L}
    (a : Data A τ f pay R p s h P T)
    (e : ∃ i, (h i).2.1 ≠ 0)
    (c : Calendar A τ f pay s z.hubs (Drain.before R p h) z.pile z.parts (z.boss ⁻¹' T) q)
    (safe : Safe (Recover.restore z.split q z.boss P) T)
    (m : k ∈ T)
    (seen : ∀ i, (d i).Valid (q i.val) (z.hubs.hub i.val) (Drain.before R p h) s)



variable [Fintype L]
theorem start_ranked (a : Data A τ f pay R p s h P T) (b : ∀ i, (h i).2.1 = 0)
    (m : k ∈ T) : ∃ l,
      let d := Ledger.initial F p s l (R.tip (tipAt R τ f l))
      d.Valid (leafTags R τ f p s k) (R.hub k) p s ∧
      d.Ranked (leafTags R τ f p s k) (R.hub k) := by
  obtain ⟨l,v⟩ := Ledger.begin_at a m b
  let d := Ledger.initial F p s l (R.tip (tipAt R τ f l))
  obtain ⟨j,_,_,t⟩ := a.initial b k m
  have short : ∀ B Y, applyAt (leafTags R τ f p s k) B Y → B = ∅ ∨ B = {j} := by
    rw [t]
    rintro B Y ⟨_,_,_,⟨rfl,_⟩|⟨rfl,_⟩⟩
    · exact Or.inl rfl
    exact Or.inr rfl
  refine ⟨l,v,fun a => (Fintype.equivFin L a).val,Fin.val_injective.comp
    (Fintype.equivFin L).injective,?_⟩
  intro i B y u h
  apply v.pack.terms.strict _ _ _ u
  obtain ⟨t,b,_⟩ := h
  obtain ⟨r,n⟩ := mem_sdiff.mp b
  obtain ⟨Y,w⟩ := v.pack.terms.actual i
  rcases short B y u with p|p
  · simp [p] at r
  rcases short _ _ w with z|z
  · exact ⟨z.symm ▸ empty_subset _,fun q => n (q r)⟩
  exact False.elim (n ((z.trans p.symm).symm ▸ r))

include a e c safe m in
theorem ranked_carry (idle : ¬Drain.active R h k) (u : ↥(TF.Children z k))
    (v : (d u).Ranked (q u.val) (z.hubs.hub u.val)) :
    (d u).Ranked (Recover.restore z.split q z.boss P k) (R.hub k) := by
  have f := c.labels.1.forgetful
  have g := (Calendar.panel a e z c).sound safe
  have occ : u.val ∈ z.boss ⁻¹' T := by
    change z.boss u.val ∈ T
    rw [show z.boss u.val = k from u.prop]
    exact m
  unfold Ledger.Ranked
  rw [← still idle u.prop,TF.same a.saved a.odd f g m idle u.prop (c.labels.1.account.blank _ occ)]
  exact v

end Calendar
end NR15.Flag.Ordered
