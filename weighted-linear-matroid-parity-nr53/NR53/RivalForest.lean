import NR53.DrainAll
import NR53.MirrorGroups

/-! With a flat chart the ports of any proposed set of real pairs are
distinct, and none collides with a singleton. This also works if the
original orientation of a leaf was reversed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Drain
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Recover Reprice Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  {u : Fin n → Fin n → F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
  {K L : Type} [DecidableEq L] {τ : Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ}
variable {pay : L → ℤ} {Q : H → Tagged F (Fin n) L}
namespace Data

section
variable (a : Data A τ f pay R p s h P T) (b : ∀ i, (h i).2.1 = 0)

section

include a b

theorem pos_inj : Function.Injective (pos R τ f) := by
  intro i j e
  unfold pos at e
  rw [a.same b,τ.left,τ.left] at e
  exact a.unique e

theorem tip_inj : Function.Injective (tipAt R τ f) := by
  intro i j e
  apply a.pos_inj b
  rw [← tip_tag,← tip_tag (R:=R) (τ:=τ) (f:=f) j,e]

theorem ports_inj (J : Finset L) : Function.Injective (R.port (J.image (tipAt R τ f))) := by
  intro ⟨i,t⟩ ⟨j,u⟩ e
  have g := congrArg R.ofAxis e
  rw [R.port_tag,R.port_tag] at g
  have k : i = j := by
    apply Subtype.ext
    obtain ⟨l,_,m⟩ := mem_image.mp i.property
    obtain ⟨q,_,v⟩ := mem_image.mp j.property
    rw [← m,← v,tip_tag,tip_tag] at g
    rw [← m,← v,a.pos_inj b g]
  subst j
  cases t <;> cases u
  · rfl
  · exact (R.diff i.val e).elim
  · exact (R.diff i.val e.symm).elim
  · rfl

theorem ports_with_units (sep : ∀ i ∈ Z, ∀ j ∈ J, τ.name i ≠ f j) :
    Function.Injective (injectPorts R Z (J.image (tipAt R τ f))) := by
  have d (i : ↥Z) (k : Ports (J.image (tipAt R τ f))) (e : i.val = R.port _ k) : False := by
    obtain ⟨l,u,v⟩ := mem_image.mp k.1.property
    apply sep i.val i.property l u
    rw [← a.owner b,e,R.port_tag,← v,tip_tag]
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · exact (d i j e).elim
  · exact (d j i e.symm).elim
  · exact congrArg Sum.inr (a.ports_inj b J e)

theorem fee_eq (j : L) : pairPrice R p (tipAt R τ f j) = pay j := by
  rw [pairPrice,tip_tag]
  apply (a.amount b j _ (tip_tag _) ?_).symm
  rw [← tip_tag (R:=R) (τ:=τ) (f:=f) j]
  exact R.diff _

end

/-! Read a given nonsingular minor as one paid choice on its original
leaves. A price is computed once per changed pair, with no cancellation
between unspecified supports. -/
section

include a b

theorem realize_flat [Fintype U]
    (sep : ∀ i ∈ Z, ∀ j ∈ J, τ.name i ≠ f j)
    (ok : ∀ j ∈ J, pos R τ f j ∈ T) (v : NonsingularOn A (scope τ f J Z)) :
    payable P T (matrixForm D.form) Z (∑ j ∈ J, pay j) := by
  have r : P = leaves R p s := funext (a.empty b)
  rw [r,leaf_sets]
  refine ⟨J.image (tipAt R τ f),?_,⟨a.ports_with_units b sep,?_⟩,?_⟩
  · intro i h
    obtain ⟨j,k,rfl⟩ := mem_image.mp h
    rw [tip_tag]; exact ok j k
  · obtain ⟨_,d⟩ := a.visible
    have g := (d.base_eq b (fun i j e => a.clean i j ((home_iff _ _ _).mp e))).1
    rwa [g,← a.reached b] at v
  · rw [sum_image (a.tip_inj b).injOn]
    exact sum_congr rfl (fun j _ => a.fee_eq b j)

end

end

/-! Payments are preserved when a layer of the saved forest is expanded.
The owner set is pulled back, leaving the omitted parts completely unused. -/
section
variable (a : Data A τ f pay R p s h P T)

section

include a

theorem reflect (z : Layer R p s h P) (e : ∀ i ∈ Z, (h i).2.1 = 0) :
    payable z.parts (z.boss ⁻¹' T) (matrixForm z.alt) Z w ↔
      payable P T (matrixForm D.form) Z w := by
  let : Finite H := Finite.of_surjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  have u := (stable z a.saved a.depth e).2
  have d := z.loaded.shape a.odd
  have q : Mirror ↑Z (Join z.parts (z.boss ⁻¹' T)) (Join P T)
      (matrixForm z.alt) (matrixForm D.form) := by
    apply z.split.by_groups (f:=z.boss) u _ (d.central a.odd) z.backed
    intro k w b x y r
    exact (d.place k r).more (fun i h => (z.belongs i).symm.trans (congrArg z.boss h))
  apply q.scalar Z.toList
  exact fun _ h => mem_toList.mp h

end

/-! Expansion terminates by the total depth of the physical records.
An arbitrary set of allowed top parts can be fixed before the expansion. -/
section

include a

theorem limited {Y : Set H} (sub : Y ⊆ T) : Data A τ f pay R p s h P Y :=
  ⟨a.visible,a.clean,a.saved,a.depth,a.odd,a.unique,fun i t => a.real i (sub t),a.fee⟩

theorem realize [Fintype U] (d : ∀ i ∈ Z, (h i).2.1 = 0)
    (sep : ∀ i ∈ Z, ∀ j ∈ J, τ.name i ≠ f j)
    (ok : ∀ j ∈ J, pos R τ f j ∈ T) (v : NonsingularOn A (scope τ f J Z)) :
    payable P T (matrixForm D.form) Z (∑ j ∈ J, pay j) := by
  generalize e : mass h = m
  induction m using Nat.strong_induction_on generalizing U H p h with
  | h m ih =>
  by_cases b : ∀ i, (h i).2.1 = 0
  · exact a.realize_flat b sep ok v
  obtain ⟨z⟩ := layer a.saved a.odd
  have g : ∀ j ∈ J, pos z.hubs τ f j ∈ z.boss ⁻¹' T := by
    intro j t
    change z.boss (z.hubs.ofAxis (τ.fst (f j))) ∈ T
    rw [z.belongs]
    exact ok j t
  apply (a.reflect z d).mp
  apply ih _ ((decrease z a.saved a.depth (not_forall.mp b)).trans_eq e)
    (a.lower z) (stable z a.saved a.depth d).1 g rfl

end

end

end Data

end NR53.Phys.Drain
