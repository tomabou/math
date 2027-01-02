import NR15.Tier.EdStorm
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


theorem install
    (g : Spacious n N H a b z D p₀ c ρ π s) :
    Tilt.Pack n N H a b H c ρ π s z.old D p₀ z.board.2.1 ∧
      Slice.Layout n N H a H z.old D p₀ z.board.2.1 ∧
      Slice.Model n N H H z.board.2.1 z.old D p₀
        (fun k => ¬heavy n z.old z.board.2.1 (Slice.sort N H a) k)
        (tint n N H a z.old D z.board.2.1) := by
  have few : D.1+1 ≤ H*H := g.run.trans (Nat.sub_le ..)
  have t : Tilt.Pack n N H a b H c ρ π s z.old D p₀ z.board.2.1 :=
    ⟨g.stored,g.room,g.tint,g.left,Or.inr ⟨g.rows,few⟩,g.count,g.rows,g.run⟩
  have light (f : ℕ → Prop) :
      Slice.Relaxed n z.old (Bands.colors n z.board.2.1) D f (H*H) := by
    rw [g.tint]
    exact Or.inr ⟨g.rows,few⟩
  have y := t.permit.toLayout
  have z₁ : Slice.Layout n N H a H z.old D p₀ z.board.2.1 :=
    ⟨y.raw,y.space,y.few,y.slots,y.large,y.active,y.narrow,g.room.span.trans y.bottom,light _⟩
  exact ⟨t,z₁,⟨y.raw,y.raw.picked_low,y.rank,y.runs,y.cols,y.runs.trans y.room,
    y.slots,y.active,y.narrow,light _⟩⟩

set_option maxHeartbeats 650000 in
theorem opening (v₀ : NR15.Port.Base t X S₀ u n e c r ρ π τ s Q A₀ A)
    (sorted : NR15.Port.Ordered u) (room : Tilt.Limit n N H a b H)
    (wide : 10*n ≤ N) (rows : 10000*(t.rows+1) ≤ H*H) :
    let g := dock N H a u c r ρ π τ s Q A₀ A
    Lines N H a u.1.2.2 ∧ Cargo.Part.Ready g N H a b H ∧
      NR15.Canopy.Sorted n g.chart ∧ g.actual = launch_base N H a u := by
  obtain ⟨f,y,h⟩ := install (airy v₀ room wide rows)
  refine ⟨?_,lined_at v₀ f h,sorted_base sorted v₀.shelf.width,rfl⟩
  unfold Lines
  rw [v₀.shelf.width]
  exact ⟨⟨‹NeZero n›,y⟩,⟨‹NeZero n›,_,h⟩⟩

end NR15.Root.Solo.Relaunch

