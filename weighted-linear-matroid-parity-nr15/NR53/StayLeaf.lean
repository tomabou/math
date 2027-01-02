import NR53.Shape

/-! Realization of a growing part, using its normalized local
pivot. Its exact output is the contraction used in the fee identity. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge

namespace Guide
variable (g : Guide E)
variable {P : H → FamilyOut F I} {s : I → ℤ} {z : I → F}
  {w b : ℤ} {x y : Ext F (I → F)}
variable (a : g.Heads)

theorem in_born (h : Alt B) :
    g.born a h P w b x y ↔
      ∃ z t, grouped P g.boss a w b z t ∧
        Wedge.push (rebase a.val (g.normLine (R.ofAxis a.val))) ((matrixForm h).C z) = x ∧
        branch R a.val (g.normLine (R.ofAxis a.val)) t = y := by
  rw [grouped,g.fibers]; rfl

theorem born_place (h : Alt B) (r : Shape R p s P) :
    Located (g.born a h P) {i | g.toHead i = a} := by
  intro w b x y q
  obtain ⟨z,t,m,rfl,_⟩ := (g.in_born a h).mp q
  exact ((g.covers r.place a m).contract _).shift (g.held a) _

theorem born_related (h : Alt B) (r : Shape R p s P) (f : E.full (R.ofAxis a.val)) :
    Related (grouped P g.boss a) (g.born a h P) (g.contract h) := by
  have e {w b x y} (q : grouped P g.boss a w b x y) :
      g.contract h x =
        Wedge.push (rebase a.val (g.normLine (R.ofAxis a.val))) ((matrixForm h).C x) := by
    have m := g.covers r.place a q
    rw [g.local_contract h a m]
    apply (m.contract _).image_eq
    intro i v
    rw [g.local_entry ((g.names a i).mp v) f,g.hot_pin a f]
  intro w x
  constructor
  · rintro ⟨b,y,v⟩
    obtain ⟨z,t,m,rfl,_⟩ := (g.in_born a h).mp v
    exact ⟨_,⟨_,_,m⟩,e m⟩
  · rintro ⟨z,⟨b,t,m⟩,rfl⟩
    exact ⟨b,_,(g.in_born a h).mpr ⟨_,_,m,(e m).symm,rfl⟩⟩

theorem growing (f : E.full (R.ofAxis a.val)) (p : I → ℤ) (t : ℕ) (i : I)
    (m : g.toHead i = a) :
    stretch p a.val (t:ℤ) i = g.advance p t i := by
  have h := (E.same ((g.names a i).mp m)).mp f
  have b : g.stage.pin i = a.val := congrArg Subtype.val m
  have l := (g.hot i).mpr h
  unfold stretch advance
  rw [g.speed,b,l]
  simp only [show (2:ℕ) ≠ 0 by decide,↓reduceIte]
  split <;> simp [sub_eq_add_neg]

theorem born_real (h : Alt B) (r : Shape R p s P) (f : E.full (R.ofAxis a.val))
    (o : ∀ i, s i % 2 = 1) (l : 0 < t)
    (m : Wedge.Compatible p s (matrixForm h) (matrixForm D.form))
    (d : ∃ q : ℤ × ℤ, ∀ i, D.c i ≠ 0 → (p i,s i) = q) :
    Realizes (g.advance p t) s (g.born a h P) (stars F a.val {i | g.toHead i = a}) := by
  have e : g.unitResolution.row (R.ofAxis a.val) a.val ≠ 0 := by
    have v := g.at_norm f
    rw [g.hot_pin a f] at v
    exact ne_zero_of_eq_one v
  have u : Realizes (stretch p a.val (t:ℤ)) s (g.born a h P)
      (stars F a.val {i | g.toHead i = a}) := by
    have v : {i | g.toHead i = a} =
        {i | g.unitResolution.together (R.ofAxis a.val) (R.ofAxis i)} := Set.ext (g.names a)
    rw [v]
    exact form_branch (E := g.unitResolution) f e o (by exact_mod_cast l) m d
      (fun i _ => r.real i)
  refine ⟨u.empty,?_,u.span⟩
  intro w b x y q
  have v := u.bound q
  refine ⟨v.1.localize (g.born_place a h r q) ?_ (g.growing a f p t),v.2⟩
  apply OnAxes.in_span _ (fun _ => on_star (L := {i | g.toHead i = a}) (g.held a))
  rw [← u.span]
  exact Submodule.subset_span ⟨_,_,_,q⟩

end Guide

/-! A part that is not full still consists of a single star.
The two endpoint velocities sum to zero on every possible pair. -/
section
variable {P : H → FamilyOut F I} {s : I → ℤ} {z : I → F}
  {w b : ℤ} {x y : Ext F (I → F)}

omit [Fintype U] [Fintype I] [DecidableEq I] in
theorem only_empty (h : Join P ∅ w b x y) : w = 0 ∧ b = 0 ∧ x = 1 ∧ y = 1 := by
  cases h with
  | empty => exact ⟨rfl,rfl,rfl,rfl⟩
  | take m => exact (Set.notMem_empty _ m).elim

omit [Fintype U] [Fintype I] [DecidableEq I] in
theorem only_one (h : P k 0 0 1 1) : Join P {k} = P k := by
  funext w b x y; apply propext
  constructor
  · intro q
    cases q with
    | empty => exact h
    | take m r v =>
      rw [Set.mem_singleton_iff] at m
      subst_vars
      rw [Set.sdiff_self] at v
      obtain ⟨rfl,rfl,rfl,rfl⟩ := only_empty v
      simpa using r
  · intro q
    simpa using Join.take (S := {k}) (Set.mem_singleton k) q (.empty _)

namespace Guide
variable (g : Guide E) (a : g.Heads)

theorem leaf_move (p s : I → ℤ) (t : ℕ) :
    leaf F (g.advance p t) s a.val {i | g.toHead i = a} =
      leaf F p s a.val {i | g.toHead i = a} := by
  apply leaf_eq
  intro i e n
  have v : g.stage.pin i = a.val := congrArg Subtype.val (show g.toHead i = a from e)
  have b := (g.aligned (c := D.c) D.form).balanced (⟨i,by rw [v]; exact n.symm⟩ : g.Others)
  change g.velocity i + g.velocity (g.stage.pin i) = 0 at b
  rw [v] at b
  rw [g.add_price,b,mul_zero,add_zero]

theorem single (f : ¬E.full (R.ofAxis a.val)) (i : I) :
    g.toHead i = a ↔ R.ofAxis i = R.ofAxis a.val := by
  rw [g.names]
  exact ⟨fun e => (E.singleton e f).symm,fun e => by rw [e]; exact E.eqv.refl _⟩

theorem leaf_old (p s : I → ℤ) (t : ℕ) (f : ¬E.full (R.ofAxis a.val)) :
    leaf F (g.advance p t) s a.val {i | g.toHead i = a} = leaves R p s (R.ofAxis a.val) := by
  rw [g.leaf_move,leaves,g.old_pin a f,Set.ext (g.single a f)]

theorem leaf_group (v : Plain E p s P) (f : ¬E.full (R.ofAxis a.val)) :
    grouped P g.boss a = leaves R p s (R.ofAxis a.val) := by
  have h : {k | E.together (R.ofAxis a.val) k} = {R.ofAxis a.val} := by
    ext k
    exact ⟨fun e => (E.singleton e f).symm,fun e => by
      change k = _ at e; subst k; exact E.eqv.refl _⟩
  rw [grouped,g.fibers,h,only_one,v _ f]
  rw [v _ f]
  exact Or.inl ⟨rfl,rfl,rfl,rfl⟩

theorem leaf_contract (h : Alt B) (f : ¬E.full (R.ofAxis a.val)) (d : NoInside R B)
    (m : leaves R p s (R.ofAxis a.val) w b x y) : g.contract h x = x := by
  have v : OnAxes {i | g.toHead i = a} x := by
    rw [Set.ext (g.single a f)]
    exact leaf_place (L := {i | R.ofAxis i = R.ofAxis a.val}) (R.own _) m
  rw [g.local_contract h a v]
  have e : (matrixForm h).C x = x := by
    rcases m with ⟨_,_,rfl,_⟩|⟨i,u,_,_,_,rfl,_⟩
    · exact Form.one _
    · rw [basisElt,basisElt,Form.two,matrix_at,d _ _ (by rwa [R.own]),map_zero,add_zero]
  rw [e]
  apply v.fixed
  intro i u
  have b : ¬ E.full (R.ofAxis i) := by rw [(g.single a f i).mp u]; exact f
  simp [entry,coeff,b]

theorem leaf_related (h : Alt B) (d : NoInside R B) (v : Plain E p s P)
    (t : ℕ) (f : ¬E.full (R.ofAxis a.val)) :
    Related (grouped P g.boss a) (g.grow a h p s t P) (g.contract h) := by
  rw [grow,ite_eq_right f,g.leaf_old a p s t f,g.leaf_group a v f]
  intro w x
  constructor
  · rintro ⟨b,y,r⟩; exact ⟨_,⟨_,_,r⟩,g.leaf_contract a h f d r⟩
  · rintro ⟨z,⟨b,y,r⟩,rfl⟩
    rw [g.leaf_contract a h f d r]; exact ⟨_,_,r⟩

end Guide

end

end NR53.Skew.Hubs
