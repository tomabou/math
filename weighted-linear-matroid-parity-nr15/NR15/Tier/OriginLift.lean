import NR15.Tier.Origin

/-! Compose the coordinate map without truncating to the price layer. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Origin
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {A : Matrix (Fin n) (Fin n) F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {K L : Type} [DecidableEq L] {τ : Reprice.Task K n} {f : L → K}
  {T : Set H} {J : Finset L} {pay : L → ℤ}
  {Q : H → Tagged F (Fin n) L} {u : Fin n → Fin n → F}

variable {v : Fin n → Fin n → F} {a : Alt A} {z : Layer R p s h P} {q : z.Tops →
    Tagged F (Fin n) L}

theorem compose (e : ∀ i, u i = z.L (v i)) (x : Channel F (Fin n)) :
    Wedge.push z.L (Wedge.push (extend v) x) = Wedge.push (extend u) x := by
  have c : z.L.comp (extend v) = extend u := by
    apply (Pi.basisFun F _).ext
    intro i
    rw [Pi.basisFun_apply,LinearMap.comp_apply]
    change z.L (extend v (axis F i)) = extend u (axis F i)
    rw [extend_axis,extend_axis,e]
  induction x using Wedge.induction with
  | scalar r => simp
  | add x y ih jh => simp only [map_add,ih,jh]
  | left x b ih =>
    rw [map_mul,map_mul,map_mul,push_gen,push_gen,push_gen,ih]
    rw [← c,LinearMap.comp_apply]

theorem Physical.lift
    (b : Exact A τ f pay z.hubs z.pile z.parts (z.boss ⁻¹' T) q)
    (e : ∀ i, u i = z.L (v i))
    (w : Physical a τ f z.hubs (z.boss ⁻¹' T) v q) :
    Physical a τ f R T u (Recover.restore z.split q z.boss P) := by
  have m (k) : Located (grouped (fun i => forget (q i)) z.boss k)
      {i | R.ofAxis i = k} := by
    rw [b.forgetful]
    intro w d x y t
    refine t.place (fun l i _ _ _ _ h => ((z.loaded l).place h).more ?_)
    intro v e
    exact (z.belongs v).symm.trans ((congrArg z.boss e).trans i)
  have takes : Takes (Use q (z.boss ⁻¹' T)) (Use (Recover.restore z.split q z.boss P) T)
      z.split.send :=
    Takes.group (fun _ => tracing_takes) m z.split.separates
  intro J _ _ x y r
  obtain ⟨x',⟨_,_,s⟩,rfl⟩ := takes r
  obtain ⟨l,g,h⟩ := w s
  have o : OnAxes Set.univ x' := s.join.place (fun i _ _ _ _ _ t => by
    rw [congrFun b.forgetful i] at t
    exact ((z.loaded i).place t).more (Set.subset_univ _))
  have eq : (z.split.localForm.plus ((matrixForm D.form).pull z.L)).C x' =
      (matrixForm z.alt).C x' := o.form_eq (fun i _ j _ => z.split.total i j)
  refine ⟨l,g,?_⟩
  change (matrixForm D.form).C (Wedge.push z.L (z.split.localForm.C x')) = _
  rw [Form.natural,← Form.combine,eq]
  rw [← compose e]
  exact congrArg (Wedge.push z.L) h

theorem physical [Fintype U] (g : Drain.Data A τ f pay R p s h P T)
    (a : Alt A) (v : View A (Recording.label τ) h (Wedge.home R) D.B u) :
    ∃ Q, Exact A τ f pay R h P T Q ∧ Determined Q T ∧ Physical a τ f R T u Q := by
  generalize y : mass h = m
  induction m using Nat.strong_induction_on generalizing U H p h u with
  | h m ih =>
  by_cases b : ∀ i, (h i).2.1 = 0
  · exact ⟨_,flat g b,deterministic (g.initial b),base g b a v⟩
  obtain ⟨z⟩ := Drain.layer g.saved g.odd
  obtain ⟨v',w,e⟩ := Released.withMap z (parent v) g.clean
  obtain ⟨q,t,d,r⟩ := ih _ ((decrease z g.saved g.depth (not_forall.mp b)).trans_eq y)
    (g.lower z) w rfl
  exact ⟨_,lift g z t,determined_lift z t d,r.lift t e⟩

end NR15.Tier.Origin
