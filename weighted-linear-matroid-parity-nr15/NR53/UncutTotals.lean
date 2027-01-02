import NR53.UncutActive
import NR53.UncutIssued

/-! The two changes of partition pay for the transfers actually emitted by the two codes. The intervening numerical updates emit no transfers. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages Packing

theorem before_debit (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Ordered n z) :
    Debit (n+1) (z.1.1.1.1.1.2+1) (owners z) (labels (control z v b₁))
      (bright w) (beforePart t (control z v b₁)) (cutSize (control z v b₁)) := by
  unfold beforePart cutSize
  rw [(local_eq h v).1,(local_eq h v).2]
  exact merge_debit (nested_before w h v a) (large_stage w h v a) (side_before w h v)

theorem after_debit (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Ordered n z) :
    Debit (n+1) (z.1.1.1.1.1.2+1) (labels (control z v b₁)) (owners (hopBack z))
      (bright w) (afterPart t (control z v b₁) (owners (hopBack z))) (cutSize (control z v b₁)) := by
  unfold afterPart cutSize
  rw [(local_eq h v).1,(local_eq h v).2]
  exact open_debit (nested_after w h v a) (large_stage w h v a) (side_after w h v)

theorem trace_debit (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Ordered n z) :
    Debit (n+1) (z.1.1.1.1.1.2+1) (owners z) (owners (hopBack z))
      (bright w) (traceTape t z v b₁ r₀) (spanOf (control z v b₁)) := by
  let c := control z v b₁
  have x i (_ : i < stops c) : 2 ≤ Held.Online.tag (inwardSteps t c i) := two_type.2
  have y i (_ : i < stops c) : 2 ≤ Held.Online.tag (outwardSteps t (backInput z v b₁ r₀) i) :=
    two_type.2
  exact ((before_debit (t:=t) w h v a).join (unchanged_debit x)).join
    ((unchanged_debit y).join (after_debit w h v a))

theorem Issuer.debit (J : Issuer F) (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Ordered n z) :
    Debit (n+1) (z.1.1.1.1.1.2+1) (owners z) (owners (hopBack z))
      (bright w) (J.commands t z v b₁ r₀) (spanOf (control z v b₁)) :=
  (trace_debit w h v a).transfer (J.agrees t z v b₁ r₀)

theorem Issuer.fee (J : Issuer F) (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F) :
    J.used t z v b₁ r₀ ≤ J.C * ((8 + bulks (J.commands t z v b₁ r₀) (spanOf (control z v b₁))) * (n+2)) := by
  rw [(J.agrees t z v b₁ r₀).bulks]
  have l : localRows (control z v b₁) ≤ localCols (control z v b₁) := by
    rw [(local_eq h v).1,(local_eq h v).2]
    exact Nat.succ_le_succ w.state.root.data.bound
  have u := J.payment t (backInput z v b₁ r₀) (owners (hopBack z)) l
  rw [show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,(local_eq h v).2] at u
  exact u

theorem span_eq (h : Denotes z n b₁) (v : Held.Frame F) :
    spanOf (control z v b₁) = 2 * (z.1.1.1.1.1.2+1+3*(n+1)) := by
  unfold spanOf leading trailing cutSize
  rw [stops_eq h,(local_eq h v).2]
  omega

/-! Concatenation is mathematical notation for successive calls to the two programs with the same intermediate state. No copy of an unbounded tape is charged as a primitive. -/
section
open Windows.Pending (span)
variable {J : Issuer F} {Q S : Tape F} {l k₀ fee : ℕ}

section

structure Batch (R : Hubs D H) (z : Cabinet F) (P : H → FamilyOut F (Fin n)) where
  seen : Look R z P
  source : Held.Frame F
  pocket : Pocket F
  head : Tops F
  cut : Denotes z n pocket
  known : ∀ i : Fin n, head i.val = topValues z i.val
  order : Ordered n z

namespace Batch
variable (a₀ : Batch R z P)

def size := spanOf (control z a₀.source a₀.pocket)
def tape (J : Issuer F) (t : ℕ) := J.commands t z a₀.source a₀.pocket a₀.head
def bill (J : Issuer F) (t : ℕ) := J.used t z a₀.source a₀.pocket a₀.head

theorem moves : Debit (n+1) (z.1.1.1.1.1.2+1) (owners z) (owners (hopBack z))
    (bright a₀.seen) (a₀.tape J t) a₀.size :=
  J.debit a₀.seen a₀.cut a₀.source a₀.order

theorem length : a₀.size = 2 * (z.1.1.1.1.1.2+1+3*(n+1)) :=
  span_eq a₀.cut a₀.source

end Batch

inductive Chain {F : Type} [Field F] [DecidableEq F] (J : Issuer F) {n : ℕ} :
    {U H : Type} → [Fintype U] → {D : Family F (Fin n) U} →
    Hubs D H → Cabinet F → (H → FamilyOut F (Fin n)) → ℕ → Tape F → ℕ → ℕ → ℕ → Prop where
  | done {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {z : Cabinet F} {P : H → FamilyOut F (Fin n)} {t : ℕ} {Q : Tape F} :
      Chain J R z P t Q 0 0 0
  | step {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {z : Cabinet F} {P : H → FamilyOut F (Fin n)} {t : ℕ} {Q : Tape F} {l k fee : ℕ}
      (e : Batch R z P)
      (tail : Chain J e.seen.peel.hubs (hopBack z) e.seen.peel.parts (t+1) Q l k fee) :
      Chain J R z P t (stitch (e.tape J t) e.size Q) (e.size+l) (k+1) (e.bill J t+fee)

theorem Chain.duration (c : Chain J R z P t Q l k₀ fee) :
    k₀ ≤ leftTime z ∧ l = k₀*(2 * (z.1.1.1.1.1.2+1+3*(n+1))) := by
  induction c with
  | done => simp
  | @step _ _ _ _ _ z _ _ _ _ _ _ e _ ih =>
    refine ⟨?_,?_⟩
    · have g := e.seen.pos
      have p := e.seen.le
      rw [Look.spent] at ih
      omega
    rw [e.length,ih.2,Nat.add_mul,Nat.one_mul,Nat.add_comm];rfl

end

/-! Amortized upper bounds for all prefixes of a sequence of stops. The number of bulk transfers is linear in the row dimension, even if there are many more axes. -/
theorem Chain.allowance (c : Chain J R z P t Q l k₀ fee) (g : Mem Bool)
    (y : ∀ d : Look R z P, Later (n+1) g (bright d)) :
    bulks Q l ≤ 2 * account (n+1) (z.1.1.1.1.1.2+1) (owners z) g ∧
    ∀ b, localCount Q l b ≤ coins (n+1) (span (z.1.1.1.1.1.2+1) (n+1) b) (owners z) g := by
  induction c generalizing g with
  | done => simp [bulks,localCount,Flex.hits]
  | @step _ _ _ _ _ z _ t Q l k fee e _ ih =>
    have d := e.moves (J:=J) (t:=t)
    obtain ⟨m,a⟩ := ih (bright e.seen) (bright_more e.seen)
    have u := y e.seen
    constructor
    · rw [bulks,hits_join,Nat.add_comm]
      exact (Nat.add_le_add m le_rfl).trans (d.full.trans (Nat.mul_le_mul_left _ u.account_le))
    intro b
    have v : span (z.1.1.1.1.1.2+1) (n+1) b ≤ n+1 := by
      cases b
      · exact le_rfl
      exact Nat.succ_le_succ e.seen.state.root.data.bound
    rw [localCount,hits_join,Nat.add_comm]
    exact (Nat.add_le_add (a b) le_rfl).trans ((d.each b).trans (u.coins_le v))

theorem Chain.transfers (c : Chain J R z P t Q l k₀ fee) :
    bulks Q l ≤ 20*(z.1.1.1.1.1.2+1) ∧
    ∀ b, localCount Q l b ≤ 2*span (z.1.1.1.1.1.2+1) (n+1) b := by
  obtain ⟨r,a⟩ := c.allowance (fun _ => false) (by intro d i x; simp)
  refine ⟨?_,fun b => (a b).trans coins_le⟩
  cases c with
  | done => simp [bulks,Flex.hits]
  | step e _ =>
    have cr := crossing_before e.seen e.cut e.source e.order
    exact r.trans ((Nat.mul_le_mul_left _ (account_bound cr.fine cr.size)).trans_eq
      (Nat.mul_assoc 2 10 _).symm)

end

end Uncut

end NR53.Phys
