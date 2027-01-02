import NR15.Flag.RefitPay
import NR15.Tier.ViMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset NR15.Run NR15.Flag.Glass NR15.Root NR15.Reel NR15.Filtered
open NR53.Branched NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {κ : Replace.Packet F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {n i j k b t l N H M : ℕ} {d : Fin n → ℕ} {μ : Fin n → Prop}
    {χ : Fin n → Bool} {m r : Mem Bool} {q : Mem ℕ}
    {ι : Type*} {T U : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap

variable {a₀ : ι → Replace.Packet F} {D₀ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ}
    {n₀ N₀ H₀ M₀ : ι → ℕ} {r₀ m₀ : ι → Mem Bool} {q₀ : ι → Mem ℕ}
    {e : Bool} {V : Grid F} {K : Matrix (Fin n) (Fin n) F}

open NR15.Spur

open NR53.Wedge.Spin.Fold NR53.Branched.Rescan.Period
variable {φ : Fin n → Fin n} {u : Map F} {Q R : ℕ} {Q₀ R₀ : ι → ℕ}


open NR53.Repair.Actual.Middle.Veil.Prefixes
variable {κ' : Replace.Packet F} {D' : Postorder.Split.Table} {p' : Mem ℕ}

abbrev Top (F : Type) := Splice.Strip F

def bare (κ : Replace.Packet F) (D : Postorder.Split.Table) (p : Mem ℕ) : Top F := (κ,D,p)
def blank : Mem Bool := fun _ => false

def forward (n H M : ℕ) (r : Mem Bool) (a : Top F) (q : Mem ℕ) (V : Grid F) :=
  near n H M r a.1 a.2.1 a.2.2 q blank true V

def exchange (n H M : ℕ) (r : Mem Bool) (a a' : Top F) (q : Mem ℕ) (u : Map F) (V : Grid F) :=
  near n H M r a'.1 a'.2.1 a'.2.2 q blank false (multiply n r u (forward n H M r a q V))

theorem unflagged {κ : Replace.Packet F} [NeZero n] :
    chain (Reel.step n κ) (Reel.flagged κ (fun _ : Fin n => False)) κ.1 = 1 :=
  Filtered.vacant (fun _ _ ⟨_,_,a⟩ => a)

theorem exchange_ok [NeZero n] (h : Probe n N H M r κ D p₀ d (fun _ => False) q blank)
    (g : Probe n N H M r κ' D' p' d (fun _ => False) q blank)
    (l : Transfer κ κ' (fun _ => False) d M (axisChange φ u))
    (y : Paired r φ u)
    (v : Match.Lined (fun i => r i.val) (Slice.fullTable κ K) V) :
    Match.Lined (fun i => r i.val) (Slice.fullTable κ' (Repair.transport (axisChange φ u) K))
      (exchange n H M r (bare κ D p₀) (bare κ' D' p') q u V) := by
  have q := l.move K
  rw [unflagged,unflagged,inv_one,Repair.transport_one,Repair.transport_one] at q
  rw [Slice.fullTable,q]
  exact g.moved (e:=false) (y.moves (h.moved (e:=true) v))

theorem no_flags (n : ℕ) : (enumerate blank n).1 = 0 := by
  have b : Compact.Size blank n = 0 := by simp [Compact.Size,blank]
  exact Nat.eq_zero_of_le_zero ((enum_le blank n).trans_eq b)

structure Free (n N H M : ℕ) [NeZero n] (r : Mem Bool) (a : Top F) : Prop where
  raw : Slice.Raw n (fun i => r i.val) a.1 a.2.1 a.2.2
  rank : Compact.Size r n ≤ H*H
  tall : a.2.1.1 ≤ H*H
  cols : n ≤ N
  rows : a.1.1 ≤ N
  runs : a.2.1.1 ≤ N
  active : 0 < M
  short : M ≤ H

theorem Free.probe [NeZero n] (a : Free n N H M r (bare κ D p₀))
    (h : Cover κ d (fun _ => False) M) (w : ∀ i : Fin n, q i.val = d i) :
    Probe n N H M r κ D p₀ d (fun _ => False) q blank :=
  ⟨⟨a.tall,by rw [no_flags];omega,a.cols,a.rows⟩,a.raw,a.rank,a.runs,a.active,a.short,
    h,w,fun _ => by simp [blank]⟩

end NR15.Flag.Refit
