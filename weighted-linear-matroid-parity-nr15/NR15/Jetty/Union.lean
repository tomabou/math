import NR15.Jetty.Near
import NR15.Pine.Tile
import NR15.Laurel.Retain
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

open NR53.Wedge.Spin.Fold NR53.Branched.Reduce NR53.Branched.Reduce.Peel

theorem survived {ys : List (Slip F (Fin n))} (s : FullRecord n f a h)
    (y : Archive n g a h) (w : Separate n g μ)
    (b : Stack n f ys) (u : Mast.Plain ys) (x : Tableau F) (d : Shape n (removed n x f).2)
    (r : Preserves f g μ) :
    Preserves (removed n x f).2 g μ := by
  have t : Fold.Partners id (twos (Spin.Fold.fold ys)) := by rw [u.compact.empty];simp [Fold.Partners]
  have l := Reduce.stack b.2 b.1
  have m : Stack n (removed n x f).2 (broad (Spin.Fold.fold ys)) :=
    (Reduce.Peel.gather (π:=fun i => x.2 i.val) l t (p₀:=x.2) (fun _ => rfl)).1
  rw [u.compact.clear] at m
  exact Preserves.trans (fun k e z => compare d s.1 m b (pure (separated s y w) b.2) e z) r

theorem Preserves.save (p : Preserves g f μ) (d : k < f.1) (u : Calm μ (A₀ k)) :
    ∃ l, Coupled n f g k l := by
  obtain ⟨l,h,s,y⟩ := p k d u
  exact ⟨_,d,h,s.zone,fun i a => congrArg List.length (y i a),s.col⟩

theorem same_count (w : Laurel.Preserved n X Y I) (d : k ≤ X.count) (i : Fin n) :
    C X.tape i k = C Y.tape i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have p : Old.area n Y.tape k = Old.area n X.tape k := w.group k d
    by_cases q : i ∈ Old.area n X.tape k
    · rw [Logbook.succ q,Logbook.succ (show i ∈ Old.area n Y.tape k by rwa [p]),ih (by omega)]
    rw [Logbook.equal q,Logbook.equal (show i ∉ Old.area n Y.tape k by rwa [p]),ih (by omega)]

theorem saved (w : Laurel.Preserved n X Y I) (d : k < X.count) (m : k ∈ I) :
    Coupled n X.tape Y.tape k k := by
  refine ⟨d,d.trans_eq w.count,(w.group k d).symm,fun i _ => same_count w d.le i,?_⟩
  intro i _
  have a := w.same k m
  have b : (X.tape.2.1.2 k).1 = (Y.tape.2.1.2 k).1 := a.pin
  have t : (Y.tape.2.1.2 k).2.2.2.1 = (X.tape.2.1.2 k).2.2.2.1 := w.time k d
  have z : X.tape.2.2 k i.val = Y.tape.2.2 k i.val := a.col _
  simp only [item,b,t,z]


end NR15.Pine
