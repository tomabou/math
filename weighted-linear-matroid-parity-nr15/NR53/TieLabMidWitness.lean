import NR53.TieLabMidReceiptPress
import NR53.TieLabMidReaderTickets
import NR53.TieLabFeedRefold

/-! The restored page bound remains valid even when there are no rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}

section
variable {k : ℕ}

theorem BoardReady.pages (b : BoardReady τ A w L J l s α Q B)
    (u : Runs.Blocks s.tape.1 (fun o => (s.tape.2.1.2 o).1) s.runs.1) :
    s.runs.1.1 ≤ 6*s.rows := by
  by_cases h : 0 < s.runs.1.1
  · obtain ⟨i,_,f⟩ := b.directory.row _ (u.room h)
    have t : 0 < (Bands.rowSet n s.raw.2.1).card :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩
    have y := b.rows
    change (Bands.rowSet s.width s.raw.2.1).card = s.rows at y
    rw [b.width] at y
    have m := b.directory.short
    omega
  omega

/-! Finish the restored postorder without invoking the lower solver twice. -/
section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}
  {op : Sparse.Diagonal F} {T : ℕ} {a₀ : Pencil F} {Y₀ : Atlas F}

theorem Receipt.finished [NeZero n]
    (b : Receipt τ A (markedCost c (chosen p newer)) L J l v d k z x) :
    let s := batch n d p 0 v newer newer z x
    let out := pressed n z x
    Raise.Finished s (Branched.layout τ) A c L J l out ∧ Glue.Ranked n out.1 out.2.1 ∧
      ReaderReady n z (prior n z x).1 (prior n z x).2 := by
  obtain ⟨u,α,Q,B,t⟩ := b.slice (newer:=newer)
  exact ⟨⟨t.holds,b.relay (newer:=newer),fun _ => le_rfl,rfl,t.twin,u.sound,
    t.directory.small,t.pages u.sound.blocks⟩,t.ranked,u⟩

end

end

/-! Record the two reads and intermediate page counts on the executed restoration. -/
section
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}
  {op : Sparse.Diagonal F} {T : ℕ} {a₀ : Pencil F} {Y₀ : Atlas F}
variable {U H₀ : Type} [Fintype U]
  {F₀ : Family F (Fin n) U} {R₀ : Hubs F₀ H₀}
  {P₀ : H₀ → FamilyOut F (Fin n)} {f : Fin n → Prop}
  {m : Fin n → Fin n} {g₀ : ↥S → Fin n} {b : Depot F}
variable {issuer : Issuer F} {d₀ : Packing.IndexStack F}

def restoration (solver : Sparse.Input F → Sparse.Stage F) (n : ℕ)
    (a₀ : Pencil F) (x : Tableau F) (s : Raise.Batch F) (labels : Mem ℕ) (T : ℕ) :=
  let y := rollback solver n a₀ x s labels T
  (y.1, settleTable n y.1 (s.done solver).1)

structure Ledger (n T : ℕ) (z : Cabinet F) (x : Tableau F)
    (a₀ : Pencil F) (s : Raise.Batch F) (out : Raise.Done F)
    (y : Cabinet F × Tableau F) : Prop where
  lower : Duty n a₀.cabinet x s out
  books : Books z (currentPin n a₀.cabinet) (piles n a₀.cabinet)
  entry : Proper n z
  cut : Proper n a₀.cabinet
  output : Measured n (2*T) y.1
  reader : ReaderReady n y.1 (prior n y.1 y.2).1 (prior n y.1 y.2).2

theorem Challenge.returned [NeZero n]
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (u : Exterior (currentPin n z) (evalAt n z.1.1.1.2) K)
    (issuer : Issuer F) (g : Solves solver) :
    let a₀ := Pencil.passes z T T
    let s := batch n d p cap v old newer a₀.cabinet x
    let y := restoration solver n a₀ x s labels T
    Duty n a₀.cabinet x s (s.done solver) ∧
      Books z (currentPin n a₀.cabinet) (piles n a₀.cabinet) ∧ Proper n a₀.cabinet ∧
      Receipt τ A (markedCost c (chosen p newer)) L J l v d (2*T) y.1 y.2 := by
  obtain ⟨h,t,r₀,m,ν,D,b,a⟩ := e.run issuer g
  exact ⟨h,t,r₀,b.receipt e u a e.starting_rates m (e.tint solver)⟩

end

end NR53.Repair.Actual.Middle
