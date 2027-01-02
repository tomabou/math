import NR15.Jetty.Near
import NR15.Pine.Tile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine




open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}

variable {u₀ u₁ : Bank.Old F n} {src : Meter.Source F n}


open NR15.Root.High NR15.Root.High.Logbook
local notation "A₀" => Old.area n f
local notation "C" => Logbook.count
set_option maxHeartbeats 750000

structure Below (f : Replace.Packet F) (Z : Set (Fin n)) (w : Bank.Old F n) : Prop where
  read : Archive n f w.owner w.pile
  cap : ∀ k < f.1, Calm (· ∈ Z) (Old.area n f k) →
    ∀ i ∈ Old.area n f k, Logbook.count f i k < (w.pile i).2.1

theorem FullRecord.below (p : FullRecord n f u₀.owner u₀.pile) :
    Below f Z u₀ := by
  refine ⟨p.archive,?_⟩
  intro k d _ i a
  have h := Logbook.inc a d
  exact h.trans_eq ((congrArg List.length (p.2 i)).trans (Logbook.length _ _))

theorem Below.step {g : Bank.Page} (q : Meter.Step src u₀ u₁ g i)
    (s : Below f src.hit u₀) : Below f src.hit u₁ := by
  refine ⟨s.read.step q,?_⟩
  intro k d x j a
  have h := s.cap k d x j a
  by_cases m : j ∈ Slope.cell u₀ i
  · exact pinned s.read q a m h (fun b => x i b q.hot.hit)
  rw [(q.fixed m).2.1]
  exact h

theorem Below.train {g : Mem Bank.Page}
    (q : Pursuit.Train src Z g d u₀ u₁ i U k t)
    (s : Below f src.hit u₀) : Below f src.hit u₁ := by
  induction q with
  | one _ _ h _ => exact s.step h
  | more _ _ h _ ih => exact ih (s.step h)

theorem Below.route {g : Mem Chain.Strip}
    (q : Descent.Route src g d u₀ u₁ k t)
    (s : Below f src.hit u₀) : Below f src.hit u₁ := by
  induction q with
  | nil => exact s
  | cons f _ ih =>
    obtain ⟨_,_,_,v,_⟩ := f.data
    exact ih (s.train v)

theorem Below.kept (w : Below f Z u₀) (y : FullRecord n g u₀.owner u₀.pile) :
    Preserves g f (· ∈ Z) := by
  intro k d t₀
  obtain ⟨i,p,_⟩ := w.read.form.named _ d
  obtain ⟨u,b,q⟩ := w.read.fetch i
  have e := w.cap k d t₀ i p
  rw [← q.height (i:=i) rfl] at e
  have h : k < u := lt_of_not_ge fun r => e.not_ge (Logbook.mono f i r)
  have m : Echo n f g (cell u₀.owner i) u g.1 := fun j t => (q _ t).trans (y.2 j).symm
  have a₁ : Shield n g Set.univ g.1 := ⟨y.1,le_rfl,fun _ _ _ _ _ => Set.subset_univ _⟩
  have y₀ : Shows g Set.univ g.1 u₀.owner u₀.pile := fun i _ => y.2 i
  exact m.seek b (y₀.cut a₁ (Set.subset_univ _)).1 h (i:=i) rfl p


end NR15.Pine
