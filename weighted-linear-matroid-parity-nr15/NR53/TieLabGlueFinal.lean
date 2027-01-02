import NR53.TieLabGlueAssemble

/-! Recover a reusable ordering certificate after replacing small components independently. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Glue
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open Refill Restitch Packing
variable {F : Type} [Field F] [DecidableEq F] {n m a b c d k l o j₀ : ℕ}
  {x y : Refill.File F} {κ κ' : Replace.Packet F}
  {R : Fin m → Fin n → Prop} {e : Fin m ↪ Fin n}
  {i j : Fin m} {u v : Fin n} {π : Fin n → ℤ}
  {r : ℕ → Fin m → ℕ} {s : ℕ → Fin n → ℕ}
  {L : Set (Fin n)}

open Observed

def plain (n : ℕ) (X : Tableau F) (κ : Replace.Packet F) : Refill.File F :=
  emptyPage n 0 (fun _ => 0) X.2 κ

def Ranked (n : ℕ) (X : Tableau F) (κ : Replace.Packet F) :=
  Restitch.Ordering (plain n X κ) n (order (plain n X κ) n)

theorem coveredArchive [NeZero n] {p r : ℕ} {S : Selection r} {X : Tableau F}
    {book : Layout p S n} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
    (t : Archived book α q X true κ) :
    Covered (plain n X κ) n 0 (plain n X κ).count α.zone := by
  obtain ⟨_,_,_,k,_⟩ := t.stored
  have c : Covered (plain n X κ) n 0 α.nodes α.zone :=
    covered k (by rw [Nat.zero_add,← t.length]; exact le_rfl)
  rw [← t.length] at c
  exact c

open Raise Phys.Uncut Phys.Uncut.Timeline.Track

theorem ranked [NeZero n] {B : Batch F} {p r h : ℕ} {S : Selection r}
    {book : Layout p S n} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
    {A : Mat F r p} {c : Fin p → ℤ} {J V : Selection p} {l : Answer}
    {L : Prices r h} {solver : Sparse.Input F → Sparse.Stage F}
    (t : Valid B book α q A c L J V l) (issuer : Issuer F) (g : Solves solver)
    (z : Restitch.Played (orderTag n B.tape) α.zone (leafFees n B.start))
    (u : RowFirst n B.raw.2.1) : Ranked n (B.done solver).1 (B.done solver).2.1 :=
  t.prepared.ordered issuer g u (ordered (x:=B.run.file) z (fun _ _ => rfl))

end NR53.Branched.Rescan.Renew.Glue
