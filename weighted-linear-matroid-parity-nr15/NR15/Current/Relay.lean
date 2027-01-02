import NR15.Current.Slide
import NR15.Current.Registry
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Current

open NR53 NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Mouth NR15.Descent NR15.Ridge
open NR15.Root.High.Logbook Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d b k t n₀ r₀ H D : ℕ}
  {i : Fin n} {j : Fin m} {e : Fin m ↪ Fin n}
  {f g u : Replace.Packet F} {p q : Scale} {X : Finset (Fin n)}
  {A : Set (Fin n)} {B : Set (Fin m)} {x y : Cabinet F}


open NR53.Phys.Bands NR53.Branched.Restart NR53.Branched.Restitch
theorem Slide.step (v : Slide p q e f g)
    (a : Catalog n x u) (b : Registry m y g) (s : Level.Sound n x) (h : Level.Sound m y)
    (r : Reduce.Peel.Trace n u f) (z : Next p q n m)
    (w : ∀ i, e i ∉ X → Balance.val q i ≤ Balance.val p (e i)) :
    Step n m p q x y e X := by
  refine ⟨w,z.bases,?_,?_⟩
  · intro i
    rw [← a.mass s,← b.mass h]
    exact (v.money (fun t => mark z t) _).trans (decline r)
  intro i
  rw [← a.mass s,← b.mass h]
  exact (v.money (fun t => factor z t) _).trans (decline r)

theorem Slide.step_to {w₀ : Package F}
    (v : Slide p q e f w₀.1.tape)
    (a : Catalog n x u) (s : Level.Sound n x)
    (b : Pine.Shape m w₀.1.tape) (l : w₀.1.width = m)
    (h : Level.Sound m (Branched.start (convert w₀).1 0))
    (r : Reduce.Peel.Trace n u f) (z : Next p q n m)
    (w : ∀ i, e i ∉ X → Balance.val q i ≤ Balance.val p (e i)) :
    Step n m p q x (Branched.start (convert w₀).1 0) e X := by
  exact v.step a ⟨b,fun i => (Cedar.played (x:=w₀.1) l i).symm⟩ s h r z w


end NR15.Current
