import NR15.Tier.FoldPulse
/-! A physical split contains at least two distinct children
with at least two axes each. The uncut entry just afterwards
is precisely the recorded contact. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

variable (y : Drain.Data B τ f₀ pay R π (Front.paint n x.1.1) h P T)
    (v : Slice x d R π h) (z : Layer R π (Front.paint n x.1.1) h P)

include y v in
theorem pinned (z : Layer R π (Front.paint n x.1.1) h P)
    (u : d < Level.depth x i.val) (e : Level.label x i.val d = i.val) :
    Slice.scalar x d i.val = 0 := by
  have a : Wedge.home R i = i := Fin.ext ((v.pin _ u.le).symm.trans e)
  rw [v.coeff y z u]
  exact a ▸ z.shear.pinned i

include y v z in
theorem separate (a : Apart x d i j) :
    Wedge.home z.hubs i ≠ Wedge.home z.hubs j := by
  intro e
  exact a.2 (((v.lower y z).pin _ a.1.1).trans
    ((congrArg Fin.val e).trans ((v.lower y z).pin _ a.1.2.1).symm))

theorem second (y : Drain.Data B τ f₀ pay R π (Front.paint n x.1.1) h P T)
    (i j : Fin n) : ∃ k, R.ofAxis k = R.ofAxis i ∧ k ≠ j := by
  by_cases a : R.hub (R.ofAxis i) = j
  · obtain ⟨k,l,u⟩ := (y.saved (R.ofAxis i)).other
    exact ⟨k,l,u.trans_eq a⟩
  exact ⟨_,R.own _,a⟩

include y v z in
theorem broad (p : Level.Sound n x) (a : Apart x d i j) :
    IndexStack.wide (Level.head x i d) (Level.cell x d (Level.head x i d)) := by
  let g := Level.head x i d
  obtain ⟨i',e,m⟩ := second (y.lower z) i g
  obtain ⟨j',f,l⟩ := second (y.lower z) j g
  have b (u w : Fin n) (t : z.hubs.ofAxis u = z.hubs.ofAxis w) : R.ofAxis u = R.ofAxis w :=
    (z.belongs _).symm.trans ((congrArg z.boss t).trans (z.belongs _))
  have c : R.ofAxis i = R.ofAxis j := (home_iff R i j).mp (a.1.near.same v)
  have d₀ : i' ≠ j' := by
    rintro rfl
    exact separate y v z a ((home_iff z.hubs i j).mpr (e.symm.trans f))
  refine ⟨i',j',?_,?_,m,l,d₀⟩
  · rw [identity p v a.1.1.le]
    exact v.site (b _ _ e) (v.whole _ _ (b _ _ e) a.1.1.le)
  rw [identity p v a.1.1.le]
  exact v.site ((b _ _ f).trans c.symm) (v.whole _ _ (b _ _ f) a.1.2.1.le)

include y v z in
theorem unmasked (a : Apart x d i j)
    (q : Uncut A ρ z.pile (Wedge.home z.hubs) z.mat C M) :
    shade x C i j = z.K i j := by
  have e := separate y v z a
  have b : R.ofAxis i = R.ofAxis j := (home_iff R i j).mp (a.1.near.same v)
  apply shadow z.K_alt
  · rw [q.exterior e,Released.same z y.clean _ _ b,Peel.K,Matrix.of_apply,ite_eq_left b]
  · rw [q.exterior (Ne.symm e),Released.same z y.clean _ _ b.symm,Peel.K,
      Matrix.of_apply,ite_eq_left b.symm]
  intro m
  exact (z.K_legal i j (by rwa [matrix_at])).2

end Wave
end NR15.Tier.Fold
