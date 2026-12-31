import NR53.SparsePressPacket
import NR53.SparsePressFlight
import NR53.ReaderRunReask
import NR53.DelayBefore
import NR53.WindowStopBoth

/-! Common numerical estimates for restarts and indexed access to the first restart. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}

variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}

open Pages.Compressed Phys.Reader.Collect.Balance

open Restitch

def books (n d c b : ℕ) :=
  ((b:ℝ)+1)*((n:ℝ)+1) + ((c:ℝ)+1)*((logFactor b:ℝ)+d) +
    ((c:ℝ)+1)*(((d:ℝ)+1)*logFactor b)

theorem books_bound (q : Fast.Cache F) (l : q.1.1.1.width ≤ n) (a : q.1.1.1.rows ≤ d)
    (m : q.1.1.1.count ≤ o) (s : q.1.1.2.1.1 ≤ b) :
    Slim.bookCost q ≤ books n d o b := by
  have f := logFactor_mono s
  unfold Slim.bookCost Slim.charge Slim.stepTime Fast.visit Fast.price books
  gcongr

def depotTime (δ : ℝ) (p r : ℕ) (z : Depot F) :=
  handLimit δ p r z.1.1.1.1.1 z.1.1.1.1.2 (tickets z) (Roll.depth (unroll z))

structure Invoice (δ : ℝ) (p r : ℕ) (z : Depot F) (a : Sheet F) : Prop where
  time : afterTime δ a ≤ depotTime δ p r z
  read : readFactor a ≤ logFactor (6*z.1.1.1.1.2+2)
  tariff : Slim.tariff (directory a) ≤ logFactor (6*z.1.1.1.1.2+2) + logFactor (tickets z)
  build : Slim.bookCost (directory a) ≤ books z.1.1.1.1.1 z.1.1.1.1.2 (tickets z) (6*z.1.1.1.1.2+2)

theorem invoice (h : 0 < δ) (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T)
    (s₀ : Rounds.Summed z) :
    Invoice δ p r z (sheet r p z v l u x) := by
  have q := pressOK a₀ b₀ c e
  have g := after_press a₀ c e
  let y := sheet r p z v l u x
  have t : (copy (sent y)).1.count ≤ tickets z := direct_size z x
  have m : (directory y).1.1.2.1.1 ≤ 6*z.1.1.1.1.2+2 := q.clipped.2
  exact ⟨limit_handed h a₀ b₀ c e s₀,logFactor_mono m,
    Nat.add_le_add (logFactor_mono m) (logFactor_mono t),books_bound _ g.2.2 g.2.1 t m⟩

end NR53.Branched.Restart
