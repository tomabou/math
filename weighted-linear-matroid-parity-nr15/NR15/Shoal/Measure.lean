import NR15.Tier.WeBefore
import NR15.Tier.UfLower
import NR15.Tier.SrOrder
import NR53.TieLabMidRunChallenge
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


open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {O : Form F (Fin n → F)} {op : Sparse.Diagonal F}
  {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}


variable {budget init σ : Fin n → ℤ} {file₀ : Refill.File F}
theorem Lower.repair_rank [NeZero n] (b : Lower τ A c L J l z x s K M)
    (v : shade n z = rowBits n s.rows)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (issuer : Issuer F) (g : HotSolves solver) :
    Glue.Ranked n (s.changes solver).1 (s.changes solver).2.1 := by
  obtain ⟨α,Q,B,D,h₀,k⟩ := b.board
  have f : Feed.Prefix n s.rows s.raw.2.1 := by
    intro i
    have q := congrFun (k.colors.trans v) i
    exact (congrArg (· = true) q).to_iff.trans decide_eq_true_iff
  exact (h₀.prepared m b.small).hot_ordered issuer g f.first
    (Glue.ordered h₀.tape.played (fun _ _ => rfl))


theorem Lower.repair_measure [NeZero n] (b : Lower τ A c L J l z x s K M)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Restart.realm τ) (currentPin n z) (piles n z))
    (d₀ : s.rows ≤ n) (v : shade n z = rowBits n s.rows)
    (l : ∀ i, labels i.val = (Recording.label τ i).val)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (issuer : Issuer F) (g : HotSolves solver) (R : ℕ) (Z : Grid F) :
    Measured n 0 (hot_workplace solver n z x s labels R Z).1 := by
  obtain ⟨α,Q,B,D,h,e⟩ := b.board
  obtain ⟨w,_,_,_,_,_,_,y⟩ := h.hot_renewed m b.small issuer g
  obtain ⟨_,k⟩ := e.linked h y
  obtain ⟨β,a⟩ := k.post y.joined.sites u t
  have j := a.tiled d₀ y.sound (posted_direct w ((e.tint y).trans v))
  have f (V : Grid F) : Measured n 0 (discharge n s.rows labels (s.changes solver) R V).1 :=
    initial_measure (file:=folio n s.rows labels (s.changes solver)) rfl
      (j.ordered a (b.repair_rank v m issuer g) l) y.count
  exact f _


end NR53.Repair.Actual.Middle
