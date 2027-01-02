import NR15.Delta.Iso
import NR15.Shore.Twist
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR53.Repair
variable {mp : Mem (ℕ × F × F)} {μ₀ : Fin n → Fin n} {xs : List (Slip F (Fin n))}
  {Z : Matrix (Fin n) (Fin n) F}

open NR53.Skew NR15.Filtered
variable {I J₀ : ℕ → Prop}


variable {op : Sparse.Diagonal F} {C C' W M M' : Matrix (Fin n) (Fin n) F}

theorem Twist.comm (q : Twist Z d op cap) (x : Reel.Orderly n f) (μ : Fin n → Prop) :
    Commute Z (productAt n f (inside f μ cap)) := by
  have h : Forest.Block {i | cap i < 2} Z := by
    intro i j a
    rw [Matrix.sub_apply] at a
    constructor
    · exact Nat.lt_of_not_ge fun v => a (sub_eq_zero.mpr (q.localAt _ v j).1)
    exact Nat.lt_of_not_ge fun v => a (sub_eq_zero.mpr (q.localAt _ v i).2)
  apply Filtered.commute
  intro k r w
  apply h.comm (x.localAt k r)
  exact Set.disjoint_left.mpr fun {i} e m =>
    Nat.not_lt_of_ge ((show 2 ≤ count f i k + 3 by omega).trans (w.1.2 _ m)) e

abbrev residual (f : Replace.Packet F) (μ : Fin n → Prop) (cap : Fin n → ℕ) :=
  productAt n f (outside f μ cap) * Shoal.charged f μ

theorem recovered (x : Reel.Orderly n f) (y : Reel.Orderly n g)
    (u : Floors f g cap 3) (q : Twist Z d op cap) (μ : Fin n → Prop)
    (e : residual g μ cap * W = Z * residual f μ cap) :
    Reel.full n g 0 V * W = Z * Reel.full n f 0 U := by
  rw [split_at_region x u.start μ,split_at_region y u.last μ,← common_product x y u μ]
  change productAt n f (inside f μ cap) * residual g μ cap * W = Z * (productAt n f (inside f μ cap) * residual f μ cap)
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,← (q.comm x μ).eq,Matrix.mul_assoc]

theorem carried (A₀ B₀ C₀ : Matrix (Fin n) (Fin n) F) :
    Repair.transport A₀ (Repair.transport B₀ C₀) = Repair.transport (A₀*B₀) C₀ := by
  simp only [Repair.transport,Matrix.transpose_mul,Matrix.mul_assoc]

theorem readable_again (x : Reel.Orderly n f) (y : Reel.Orderly n g)
    (u : Floors f g cap 3) (q : Twist Z d op cap) (μ : Fin n → Prop)
    (e : residual g μ cap * W = Z * residual f μ cap) (C : Matrix (Fin n) (Fin n) F) :
    Repair.transport Z (Uncut.change C (Old.basis n f U)) =
      Uncut.change (Repair.transport W C) (Old.basis n g V) := by
  rw [Reel.basis,Reel.basis,transport_change,transport_change,carried,carried,
    recovered x y u q μ e]


end NR15.Root.High.Logbook
