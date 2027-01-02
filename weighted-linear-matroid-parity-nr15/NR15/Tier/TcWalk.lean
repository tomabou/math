import NR15.Tier.TcPop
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
variable [DecidableEq F] {x y : Cabinet F}

theorem tight (a : InputOK R x.1.1.1.1) :
    Tight n x ↔ Forest R (evalAt n x.1.1.1.2) (piles n x) := by
  have e (i : Fin n) : {j | currentPin n x j = currentPin n x i} =
      {j | R.ofAxis j = R.ofAxis i} := by
    ext j
    rw [(printed a).1]
    exact home_iff R j i
  simp only [Tight,e]
  rw [(printed a).1]
  unfold Wedge.home
  exact ⟨fun v k => by simpa only [R.own] using v (R.hub k),fun v i => v _⟩

theorem Tight.advance (b : Tight n x) (a : ∀ i, TrueDepth (piles n x i)) (w : Look R x P) :
    Tight n (hopBack x) := by
  have v : Forest (startHubs R x.1.1) (evalAt n x.1.1.1.2) (piles n x) :=
    (tight w.state.root.data).mp b
  have y : Forest w.parts w.price w.stored :=
    fun m => record a (visible w) w.prefer v (fun i l => (w.shear_tie i l).symm)
      (StepView.bounds w) m
  apply (tight w.next.root.data).mpr
  have r : evalAt n (hopBack x).1.1.1.2 = w.price := w.priced
  rw [r,StepView.newpile w]
  rw [← w.priced] at y ⊢
  exact release y w.peel (fun i u => (StepView.released w _ u).1)

theorem Tight.walk (b : Tight n x) (a : ∀ i, TrueDepth (piles n x i)) (w : Walk R x P y) :
    Tight n y := by
  induction w with
  | stop => exact b
  | step v _ ih => exact ih (b.advance a v) (StepView.next_depth v a)

theorem Tight.blank (a : ∀ i, (piles n x i).2.1 = 0) : Tight n x :=
  fun _ => .flat fun k _ => a k

theorem Tight.link (a : Tight n x) (b : ∀ i, Same (piles n x i) (piles n y i))
    (d : ∀ i, (piles n x i).1 = (piles n y i).1)
    (v : currentPin n x = currentPin n y)
    (z : evalAt n x.1.1.1.2 = evalAt n y.1.1.1.2) : Tight n y := by
  intro k
  rw [← v,← z]
  exact (a k).equal (fun i _ => b i) (fun _ _ => rfl) (fun i _ => d i)

end NR15.TwinTree
