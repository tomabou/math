import NR15.Tier.TdScaled
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}

structure Two (w : Look R x P) (i j : Fin n) (m : Mode F) : Prop where
  twin : Twin R i j
  own : Petal.Solo w.guide i
  role : Role w.guide i j m

theorem twice (v : SoloPair w.guide color h i j m) : Two w i j m :=
  ⟨⟨v.part.left,v.part.right,v.part.diff,v.part.only⟩,v.held.solo _ (by rw [v.head];exact v.keep),v.role⟩

theorem Two.points (v : Two w i j m) (f : w.res.full (R.ofAxis i)) :
    w.guide.point i = i :=
  Twin.old_pin (R:=startHubs R x.1.1) (j:=j) ⟨v.twin.left,v.twin.right,v.twin.diff,v.twin.only⟩ (visible w) w.prefer v.own f

theorem Two.pin (v : Two w i j m) : w.guide.stage.pin i = i := by
  by_cases f : w.res.full (R.ofAxis i)
  · exact (ite_eq_left f).trans (v.points f)
  exact (ite_eq_right f).trans v.twin.left

theorem Two.left (v : Two w i j m) : w.guide.coeff i = 0 := by
  rw [Guide.coeff]
  split
  next f => exact (f.2 (v.points f.1).symm).elim
  rfl

theorem Two.edge (v : Two w i j m) : w.parts.ofAxis j = w.parts.ofAxis i :=
  Subtype.ext (w.guide.together v.twin.right)

theorem Two.right (v : Two w i j m) : w.guide.coeff j = m.2 := by
  obtain ⟨t,_,a⟩ := v
  have f (z : ¬w.res.full (R.ofAxis i)) : w.guide.coeff j = 0 := by
    rw [Guide.coeff]
    exact ite_eq_right fun e => z (by rw [← t.right];exact e.1)
  cases a with
  | cold d => exact f (w.res.inactive d)
  | sink _ z => exact f z
  | heat => rfl

theorem Two.foot (v : Two w i j m) : w.guide.stage.level i = m.1 := by
  cases v.role with
  | cold d => exact (w.guide.cold _).mpr d
  | sink d f =>
    have a := mt (w.guide.cold i).mp d
    have b := mt (w.guide.hot i).mp f
    have := w.guide.stage.max i
    dsimp only;omega
  | heat d => exact (w.guide.hot _).mpr d

theorem Two.leg (v : Two w i j m) : w.guide.stage.level j = m.1 :=
  (w.guide.stage.common j).symm.trans (by rw [w.guide.together (show (startHubs R x.1.1).ofAxis j = (startHubs R x.1.1).ofAxis i from v.twin.right),v.pin,v.foot])

theorem Two.due (v : Two w i j m) (a : Coiled x j s) :
    w.opening (w.parts.ofAxis i) ↔ opens s m (elapsed x) := by
  rw [StepView.marked,Recording.dueNow,endsAt,v.foot,opens,Solo.expires,a.len,lengths v.twin w.state]
  exact ⟨fun ⟨e,u,y⟩ => ⟨⟨e,u⟩,y.symm⟩,fun ⟨⟨e,u⟩,y⟩ => ⟨e,u,y.symm⟩⟩

theorem Two.limit (v : Two w i j m) (a : Coiled x j s) :
    NR15.Solo.expires s m → elapsed x ≤ (coil s).1 := by
  rintro ⟨e,u⟩
  rw [a.len] at u ⊢
  exact StepView.bounds w j (v.leg.trans e) u

end NR15.Chamber
