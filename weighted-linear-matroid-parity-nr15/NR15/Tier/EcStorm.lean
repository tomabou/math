import NR15.Tier.EaStorm
import NR15.Tier.EbStorm
import NR15.Port.Issue
import NR15.Root.MdCarrier
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice NR15.Root.Needles
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H a b : ℕ} [NeZero n]
  {κ : Replace.Packet F} {χ : Fin n → Bool}
  {v : Mem Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}

variable {K : Matrix (Fin n) (Fin n) F} {V : Grid F}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {ns Ns Hs as₀ bs : ι → ℕ} {ls : ι → Mem Bool}
  {ps : ι → Mem ℕ} {Ds : ι → Postorder.Split.Table} {ks : ι → Replace.Packet F}

open NR53.Nested NR53.Wedge.Spin.Deferred.Nested.Cut

open NR15.Root.Cargo NR15.Root.Pivot NR15.Root.Mid NR15.Digit NR15.Flag
open NR53.Branched.UpperFile NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Wedge.Recover
variable {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {u : NR15.Port.Data F} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {c : Upper (Fin n)} {r ρ : Fin n → Fin n} {π τ : Fin n → ℤ}
  {s : Fin n → Bool} {Q : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
  {z : Shelf F} {x : Pivot.Scroller F}


def launch_grid (N H a : ℕ) (x : Pivot.Scroller F) :=
  draft x.1.width N H a x.1.old x.2.1 x.2.2 x.1.board.2.1 x.1.board.2.2

def launch_base (N H a : ℕ) (u : NR15.Port.Data F) :=
  Pivot.wheel u.1.2.2.1 (launch_grid N H a u.1.2.2) u.1.2.2.2.1 u.1.2.2.2.2

def dock (N H a : ℕ) (u : NR15.Port.Data F) (c : Upper (Fin n))
    (r ρ : Fin n → Fin n) (π τ : Fin n → ℤ) (s : Fin n → Bool)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)) : Cargo.Part F n :=
  ⟨u.1.2.2.1,launch_grid N H a u.1.2.2,u.1.2.2.2.1,u.1.2.2.2.2,c,r,ρ,π,τ,s,Q,A₀,A⟩

def Lines (N H a : ℕ) (x : Pivot.Scroller F) : Prop :=
  Slice.Exact x.1.width N H a H x.1.old x.2.1 x.2.2 x.1.board.2.1 ∧
  Slice.Bounds x.1.width N H H x.1.board.2.1 x.1.old x.2.1 x.2.2
    (tint x.1.width N H a x.1.old x.2.1 x.1.board.2.1)

structure Spacious (n N H a b : ℕ) [NeZero n] (z : Shelf F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (c : Upper (Fin n)) (ρ : Fin n → Fin n) (π : Fin n → ℤ)
    (s : Fin n → Bool) : Prop where
  stored : Pivot.Stored n c π s z.old D p₀ z.board.2.1
  room : Tilt.Limit n N H a b H
  tint : Bands.colors n z.board.2.1 = s
  left : Weave.Anchored N H a c ρ s
  count : z.old.1 ≤ N
  rows : 100*Fintype.card {i // s i = true}+10 ≤ H*H
  run : D.1 + 1 ≤ H*H - Fintype.card {i // s i = true}

theorem airy (v₀ : NR15.Port.Base t X S₀ u n e c r ρ π τ s Q A₀ A)
    (room : Tilt.Limit n N H a b H) (wide : 10*n ≤ N)
    (rows : 10000*(t.rows+1) ≤ H*H) :
    Spacious n N H a b u.1.2.2.1 u.1.2.2.2.1 u.1.2.2.2.2 c ρ π s := by
  have tint : Bands.colors n u.1.2.2.1.board.2.1 = s := funext v₀.shelf.values.color
  have count := Rank.concise u.1.2.2.1.old s c ⟨_,_,_,_,_,v₀.shelf.tape⟩ v₀.shelf.length v₀.stored.short
  have pos := NeZero.pos n
  have width := v₀.height
  have q := v₀.stored
  have raw : Slice.Raw n (Bands.colors n u.1.2.2.1.board.2.1) u.1.2.2.1.old u.1.2.2.2.1 u.1.2.2.2.2 := by
    rw [tint]
    exact q.bound.toRaw
  have runs := short_directory raw q.cpt (by rw [tint]; exact q.window)
  rw [tint] at runs
  exact ⟨q,room,tint,fun _ _ v i h => (v₀.entire i (v.below h)).elim,
    by omega,by omega,by omega⟩

theorem sorted_base (g : NR15.Port.Ordered u) (h : u.1.2.2.1.width = n) :
    NR15.Canopy.Sorted n u.1.2.2.1.old := by
  rw [← h]
  exact g

theorem lined_at
    (v₀ : NR15.Port.Base t X S₀ u n e c r ρ π τ s Q A₀ A)
    (tray : Tilt.Pack n N H a b H c ρ π s u.1.2.2.1.old u.1.2.2.2.1 u.1.2.2.2.2 u.1.2.2.1.board.2.1)
    (dem : Model n N H H u.1.2.2.1.board.2.1 u.1.2.2.1.old u.1.2.2.2.1 u.1.2.2.2.2
      (fun k => ¬heavy n u.1.2.2.1.old u.1.2.2.1.board.2.1 (Slice.sort N H a) k)
      (tint n N H a u.1.2.2.1.old u.1.2.2.2.1 u.1.2.2.1.board.2.1)) :
    Cargo.Part.Ready (dock N H a u c r ρ π τ s Q A₀ A) N H a b H := by
  refine ⟨v₀.shelf,tray,?_⟩
  have z := v₀.shelf.width
  change Match.Lined _ _ (launch_grid N H a u.1.2.2)
  unfold launch_grid
  rw [z]
  apply entered_draft dem
  rw [tray.tint]
  exact v₀.shelf.values.row

end NR15.Root.Solo.Relaunch

