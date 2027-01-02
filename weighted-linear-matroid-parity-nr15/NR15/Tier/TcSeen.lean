import NR15.Tier.TcChange
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.TwinTree
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : ℕ}

theorem visible [DecidableEq F] {x : Cabinet F} (w : Look R x P) : w.res.Visible := by
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨R.hub k,R.own _⟩)
  obtain ⟨C,g,s,_,v⟩ := EchoCheck.ranked w.state.root.lit
  have a : Shows (contact x) (s.picked w.state.root.lit) := s.show_new w.state.root.lit
  intro l c b u
  have q := (w.view.full (R.hub l)).mpr (by change w.res.full (R.ofAxis (R.hub l));rw [R.own];exact u)
  have y := (a.full _).mp q
  change C.full (R.ofAxis (R.hub l)) at y
  rw [R.own] at y
  exact v _ c b y

theorem larger (R : Hubs D H) (i : Fin n) : ∃ j, R.ofAxis j = R.ofAxis i ∧ j ≠ i := by
  by_cases v : R.hub (R.ofAxis i) = i
  · obtain ⟨k,d⟩ := R.exists_tip (R.ofAxis i)
    exact ⟨R.tip k,d,fun e => R.diff k (e.trans (by rw [d,v]))⟩
  exact ⟨_,R.own _,v⟩

theorem contain (R : Hubs D H)
    (u : duo S i j) (m : ∀ a b, R.ofAxis a = R.ofAxis b → b ∈ S → a ∈ S) :
    ∀ a ∈ S, R.ofAxis a = R.ofAxis i := by
  obtain ⟨l,t,e⟩ := larger R i
  have r := (u.2.2.2 _ (m _ _ t u.1)).resolve_left e
  intro a y
  rcases u.2.2.2 a y with rfl|rfl
  · rfl
  exact (congrArg R.ofAxis r.symm).trans t

variable {M : g.Heads}

theorem same (w : duo {k | g.toHead k = M} M.val j) (a) :
    g.toHead a = M ↔ R.ofAxis a = R.ofAxis M.val := by
  refine ⟨contain R w ?_ a,fun p => (Subtype.ext (g.together p)).trans (g.held M)⟩
  intro i k c y
  exact (Subtype.ext (g.together c)).trans y

theorem single (w : duo {k | g.toHead k = M} M.val j) : Solo g M.val := by
  intro r v
  have u : g.toHead (R.hub r) = M := Guide.into.mpr (by rw [R.own];exact v)
  simpa only [R.own] using (same w _).mp u

theorem pinned (w : duo {k | g.toHead k = M} M.val j)
    (f : E.full (R.ofAxis M.val)) (a : E.Visible) (b : Prefer g) :
    R.hub (R.ofAxis M.val) = M.val := by
  have r := R.own (R.ofAxis M.val)
  rcases w.2.2.2 _ ((same w _).mpr r) with d|d
  · exact d
  exfalso
  have y : R.ofAxis j = R.ofAxis M.val := (same w _).mp w.2.1
  have z : Twin R j M.val :=
    ⟨by rw [y];exact d,y.symm,w.2.2.1.symm,fun k u =>
      (w.2.2.2 _ ((same w _).mpr (u.trans y))).symm⟩
  have m := z.old_pin a b (by rw [Solo,y];exact single w) (by rw [y];exact f)
  have t : g.point j = M.val := (show g.point j = g.stage.pin j from (ite_eq_left (show E.full (R.ofAxis j) by rw [y];exact f)).symm).trans (congrArg Subtype.val (show g.toHead j = M from w.2.1))
  exact w.2.2.1 (t.symm.trans m)

end NR15.TwinTree
