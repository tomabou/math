import NR53.TieLabMidObserver

/-! The lower request retains its full row map and its local time allowance. -/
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
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F} {b : Bool}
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

structure BoardReady (τ : Reprice.Task (Ordinary.Name p S) n) (A : Mat F r p)
    (w : Fin p → ℤ) (L : Prices r h) (J : Selection p) (l : Answer)
    (s : Raise.Batch F) (α : Spin.Structure (Fin n)) (Q : Fin n → ℤ)
    (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  width : s.width = n
  count : s.pairs = p
  holds : Holds A w L J S (Branched.layout τ) s.rows s.input.1 l s.start
  twin : Branched.Twin (Branched.layout τ) (shades n s.start)
  sites : Branched.Aligned (Branched.layout τ) α
  directory : Directory n s.raw.2.1 s.run.file s.runs
  tags : Tags α s.heads
  tape : Replayed α Q s.start s.tape B

structure Sliced (τ : Reprice.Task (Ordinary.Name p S) n) (z : Cabinet F)
    (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (x : Tableau F) (s : Raise.Batch F) (α : Spin.Structure (Fin n))
    (Q : Fin n → ℤ) (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (D : Matrix (Fin n) (Fin n) F) : Prop where
  keyed : Keyed α (currentPin n z)
  colors : readColors n s.start = shade n z
  basis : Retie.Between (shade n z) (evalAt n z.1.1.1.2) Q
    (Gauge.relabel M (changeOf τ x (slips z))) (mat B) D
  localD : Internal (currentPin n z) D
  chart : readable n s.start = Uncut.change (transport D K) (mat B)
  time : ∀ i : Fin n, |leafValues n s.start i - leafValues n x i| +
    (spanAt s.tape i.val : ℤ) ≤ Repair.length (piles n z i)

end NR53.Repair.Actual.Middle
