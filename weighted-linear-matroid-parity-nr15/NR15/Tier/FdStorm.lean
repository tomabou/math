import NR15.Tier.EcStorm
import NR15.Root.MdFolioSort
import NR15.Cedar.Blank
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

open NR53.Branched.Restart NR53.Phys.Recording
open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
open NR15.Tier.Study (span)
open NR53.Phys.Reader

variable {η : Replace.Packet F} {p₁ l w : Mem ℕ} {σ : Fin n ≃ Fin n}
    {ξ : Upper (Fin n)} {P : FamilyOut F (Fin n)}
    {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR15.Cedar


theorem seed_pad (z : Seed F) (pos : 0 < z.width) : Padded z.width z.transform := by
  intro k y i h
  have non (l) : ¬ (z.bundle.joins l).mem i := by
    change ¬ (Bag.gather (z.key (z.board.grid z.bands)) (fun j => j % z.width)
      z.widths l).mem i
    rw [Bag.read]
    rintro ⟨j,_,_,r⟩
    exact (Nat.not_lt_of_le h) (r ▸ Nat.mod_lt _ pos)
  have pre (l) : ((z.bundle.record l).1 (l-1)).2.2.2.2 i = false := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Nat.add_sub_cancel,z.bundle.read _ _ (Nat.lt_succ_self _)]
      change z.bundle.flags (z.bundle.record l) l i = false
      rw [Bundle.flags,(Bag.formed _ _ _ _).2 (non l)]
      unfold Bundle.enter
      split
      · exact ih
      rfl
  change ((z.bundle.record z.depth).1 k).2.2.2.2 i = false
  change k < z.depth at y
  rw [z.bundle.read _ _ y]
  change z.bundle.flags (z.bundle.record k) k i = false
  rw [Bundle.flags,(Bag.formed _ _ _ _).2 (non k)]
  unfold Bundle.enter
  split
  · exact pre _
  rfl

theorem rated_over
    (h : Shelf.Ok z c r ρ π τ s Q A₀ A)
    (v : Weave.Rated n z.old c.zone π)
    (f : Cargo.FirstOn s c.zone)
    (g : Macro.Migrate.Trace n s z.old η (ordered n z.board.2.1) D p₀ p₁) :
    Weave.Rated n η ((ordered n z.board.2.1) ⁻¹' c.zone) (π ∘ ordered n z.board.2.1) := by
  let σ := ordered n z.board.2.1
  have eq := f.resorted z.board.2.1 (funext h.values.color)
  have prev (l) (t : l < z.old.1) : Old.area n z.old l ⊆ c.zone :=
    fun _ y => h.tape.taped.span.inside l (Nat.zero_le _)
      (by rw [Nat.zero_add,← h.length];exact t) _ y
  intro y q d
  have v₀ := g.rebase v q d
  have len : y.count = η.1 := congrArg Prod.fst q
  have src (k) (hk : k < y.count) : ∃ i ∈ Old.area n y.tape k, (y.flags k).1 = i.val := by
    change ∃ i ∈ Old.area n y.tape k, (y.tape.2.1.2 k).1 = i.val
    rw [q]
    exact g.available (hk.trans_eq len)
  refine rank_of_wins (fun k hk => ?_) ?_
  · apply v₀.wins (ν:=fun i => σ i ∉ c.zone) hk _ _ (src k hk)
    · intro i j hi hj
      have m : σ.symm (σ i) < σ.symm (σ j) ↔ σ i < σ j :=
        eq _ (not_not.mp hi) _ (not_not.mp hj)
      rw [σ.symm_apply_apply,σ.symm_apply_apply] at m
      exact m.symm
    intro i z
    rw [q] at z
    have sk : k < _ := (hk.trans_eq len).trans_eq g.count
    exact not_not.mpr (prev k sk ((g.zone sk _).mp z))
  intro k hk
  obtain ⟨i,_,z⟩ := src k hk
  exact ⟨i,z⟩

end NR15.Root.Solo.Relaunch

