import NR15.Flag.VirtualLimit
import NR15.Flag.VirtualDeliver
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR15.Root.Cargo.Insert
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}


open NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
variable {side₀ : EntryData F} {R : ℕ}


abbrev Input (F : Type) := Pivot.Scroller F × ℕ × ℕ × ℕ
def opening (x : Input F) := Pivot.primer x.1.1 x.1.2.1 x.1.2.2
def mount (x : Input F) : Mounted F :=
  ((x.1.1,x.2.1),(Pivot.report (opening x)).2)
def applyCut (x : Input F) : Pivot.Scroller F := deliver (mount x)

structure Can (x : Input F) (N b : ℕ) : Prop where
  idle : Tilt.Enabled (opening x) N x.2.2.1 b x.2.2.2
  size : fare (mount x) ≤ 8 * (N*(x.2.2.1*x.2.2.1))
  count : amount x.1.1 (routes x.1.1 x.2.1) ≤ x.1.1.old.1+(roster x.1.1).1

variable (x : Scheme I g.z g.shape g.owner t)
local notation "dest" => patched g t x


theorem issued : applyCut (g.actual,t,H,M) = (dest).actual := rfl

include x in
theorem can (v : g.Ready N H a b M) : Can (g.actual,t,H,M) N b := by
  have ok := Tilt.Flex.enabled (z:=g.z) (flexible v) v.ok
  refine ⟨ok,?_,x.pass.ceiling⟩
  change fare ((g.z,t),(trial g).1,(trial g).2) ≤ 8*(N*(H*H))
  have r := left x v
  have w := v.ok.width
  have c := v.tray.count
  have y := v.tray.rows
  have e := v.tray.room.room
  obtain ⟨_,d⟩ := supported v
  have u : (slices g.z t (trial g).1).1 + 1 ≤ H*H - Fintype.card {i // g.bits i = true} :=
    (offset_bounds x v).2
  have h : 0 < N := by omega
  have h₁ : 0 < H*H := by omega
  have j : ReserveSplit.Registry.bill g.z ≤ (4*N)*(H*H) := by
    unfold ReserveSplit.Registry.bill
    exact Nat.mul_le_mul (by omega) (by omega)
  have k : g.z.old.1*((trial g).1.1+1) ≤ N*(H*H) := Nat.mul_le_mul c (by omega)
  have l : (slices g.z t (trial g).1).1*(g.z.width+1) ≤ H*H*N :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_assoc] at j
  rw [Nat.mul_comm _ N] at l
  have := Nat.mul_pos h h₁
  simp only [fare]
  omega

set_option maxHeartbeats 500000 in
theorem paid (X : ι → Input F) {N' b' : ι → ℕ} (d : 0 < δ) (a₀ : Budget T)
    (v : ∀ i, Can (X i) (N' i) (b' i))
    (cost : ∀ i, Tilt.idleFee δ (N' i) (X i).2.2.1 (X i).2.2.2 ≤ T i)
    (work : ∀ i, (N' i:ℝ)*((X i).2.2.1*(X i).2.2.1) ≤ T i) :
    Paid F X (fun i => applyCut (X i)) T := by
  have a : Fixed F (fun y : Input F => (opening y,y.2.2)) := by
    unfold opening Pivot.primer Pivot.starter
    circuit
  have b := (a.paid X a₀).seq ((Tilt.paid_report d (fun i => (v i).idle)).mono cost)
  have k : Paid F X X T := Paid.input
  have e : Paid F X (fun i => mount (X i)) T :=
    (k.fst.fst.pair k.snd.fst).pair b.snd
  let w := fun i => (8:ℝ)*T i
  have u : Budget w := fun i =>
    (a₀ i).trans (le_mul_of_one_le_left (by linarith [a₀ i]) (by norm_num))
  have r (i) : (fare (mount (X i)):ℝ) ≤ w i := by
    have : (fare (mount (X i)):ℝ) ≤ ↑(8 * (N' i*((X i).2.2.1*(X i).2.2.1))) := Nat.cast_le.mpr (v i).size
    push_cast at this
    exact this.trans (mul_le_mul_of_nonneg_left (work i) (by norm_num))
  exact e.seq ((paid_deliver _ u r (fun i => (v i).count)).grow 8 (by
    intro i
    norm_num [w]))

end NR15.Root.Cargo.Insert
