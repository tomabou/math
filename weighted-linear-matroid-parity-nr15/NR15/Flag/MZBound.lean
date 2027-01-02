import NR15.Flag.MZTrace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}


open NR53.Repair.Actual.Forest Matrix NR53.Contacts.Remap
open NR15.Spur NR15.Filtered NR15.Reel NR15.Height
variable {e : Fin n ≃ Fin n} {χ : Fin n → Bool}
  {κ η : Replace.Packet F} {k l : ℕ} {i : Fin n}
  {Z R : Set (Fin n)} {lit : Mem Bool} {p₁ : Mem ℕ}
namespace Trace
variable (w : Trace n χ κ η e D p₀ p₁)
include w

theorem key (b : k < κ.1) : point η k = (e.symm (Old.pin n κ k)).val := w.place b

theorem runs : Runs.Blocks η.1 (point η) D := by
  rw [w.count]
  have a : Runs.Blocks κ.1 (point κ) D := w.origin.blocks
  refine ⟨a.zero,a.last,a.step,?_⟩
  intro t h o l r
  have q : point κ o = point κ (Runs.tip D t) := a.same t h _ l r
  rw [w.key (r.trans_le (a.upper h)),w.key (a.room h)]
  have m : Old.pin n κ o = Old.pin n κ (Runs.tip D t) := by
    apply Fin.ext
    exact (w.origin.proper (r.trans_le (a.upper h))).addr.symm.trans
      (q.trans (w.origin.proper (a.room h)).addr)
  rw [m]

theorem sound : Splice.Sound n (η,D,p₁) := by
  have a : Runs.Blocks κ.1 (point κ) D := w.origin.blocks
  refine ⟨w.width,w.runs,?_⟩
  intro t b o l r i y x u
  change i < η.2.1.1 at y
  change i ≠ point η o at x
  let j : Fin n := ⟨i,y.trans_eq w.width⟩
  have h : o < κ.1 := r.trans_le (a.upper b)
  change η.2.2 o j.val ≠ 0 at u
  rw [w.column h] at u
  have p : (e j).val ≠ point κ o := by
    intro v
    have z : e j = Old.pin n κ o := Fin.ext (v.trans (w.origin.proper h).addr)
    rw [w.key h,←z,Equiv.symm_apply_apply] at x
    exact x rfl
  change p₁ (t*η.2.1.1+j.val) = o
  rw [w.width,w.address _ b]
  have m := w.origin.sound
  have g := m.tracks _ b o l r (e j).val ((e j).isLt.trans_eq m.width.symm) p u
  change p₀ (t*κ.2.1.1+(e j).val) = o at g
  rwa [show κ.2.1.1=n from m.width] at g

theorem bound : Needles.Bound n (χ ∘ e) η D p₁ := by
  refine ⟨⟨w.straight,w.sound⟩,?_⟩
  intro k b
  have m : (η.2.1.2 k).2.2.2.1 = (κ.2.1.2 k).2.2.2.1 := w.slots.time k (b.trans_eq w.count)
  rw [m]
  exact w.origin.pos _ (b.trans_eq w.count)
end Trace
end NR15.Flag.Macro.Migrate
