import NR53.SparsePressConnect
import NR53.PinTrafficBound

/-! A structural bound for every anchored input. No bound on the number of individual updates is assumed. -/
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

open Phys.Reader.Collect.Splitter

def readLimit (n d c H : ℕ) : ℝ :=
  ((n + 12*(n*(2*d+2)+2*c)+4) * (logFactor n+logFactor H) : ℕ)

def openingLimit (n d c H : ℕ) :=
  readLimit n d c H + c + Reduce.line d * Reduce.line n

theorem changes_le (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (s₀ : Rounds.Summed z) :
    eventCount (unroll z) ≤ z.1.1.1.1.1*(2*z.1.1.1.1.2+2) + 2*tickets z := by
  have g := a₀.reader_ready s₀
  obtain ⟨r,c⟩ := original_color a₀ b₀
  have u := Phys.Reader.Collect.Traffic.total_events (lit:=x.1.2.1) g r
  rw [c] at u
  rw [eventCount,g.size]
  exact u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (quick_length g)) _)

theorem limit_read (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (s₀ : Rounds.Summed z) :
    readerFee (unroll z) ≤ readLimit z.1.1.1.1.1 z.1.1.1.1.2 (tickets z) (Roll.depth (unroll z)) := by
  have c := changes_le a₀ b₀ s₀
  simp only [readerFee,readLimit,rate,firstView,(a₀.reader_ready s₀).size]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))

theorem limit_open (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (s₀ : Rounds.Summed z) :
    openTime (sheet r p z v l u x) ≤
      openingLimit z.1.1.1.1.1 z.1.1.1.1.2 (tickets z) (Roll.depth (unroll z)) := by
  have t := direct_value a₀
  unfold directFee at t
  exact add_le_add (add_le_add (limit_read a₀ b₀ s₀) le_rfl)
    (le_of_eq (add_left_cancel t))

end NR53.Branched.Restart
