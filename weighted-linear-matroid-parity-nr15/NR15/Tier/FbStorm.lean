import NR15.Tier.FaStorm
import NR15.Root.MdFolioSort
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


theorem old_order
    (v₀ : NR15.Port.Base t X S₀ u n e c r ρ π τ s Q A₀ A)
    (x : NR15.Port.Monochrome u) : Cargo.FirstOn s c.zone := by
  obtain ⟨d,y⟩ := x
  rw [v₀.shelf.width] at y
  have g (i : Fin n) (w : i ∈ c.zone) : s i = decide (i.val < d) :=
    (v₀.shelf.values.color i).symm.trans (y i ((v₀.real i).mpr w))
  intro i a j b y z
  rw [g i a] at y
  rw [g j b] at z
  exact show i.val < j.val from lt_of_lt_of_le (of_decide_eq_true y) (le_of_not_gt (of_decide_eq_false z))

theorem old_sorted
    (h : Shelf.Ok z c r ρ π τ s Q A₀ A)
    (o : NR15.Canopy.Sorted n z.old)
    (f : Cargo.FirstOn s c.zone)
    (g : Macro.Migrate.Trace n s z.old η (ordered n z.board.2.1) D p₀ p₁) :
    NR15.Canopy.Sorted n η := by
  let σ := ordered n z.board.2.1
  have eq := f.resorted z.board.2.1 (funext h.values.color)
  have prev (l) (t : l < z.old.1) : Old.area n z.old l ⊆ c.zone :=
    fun _ y => h.tape.taped.span.inside l (Nat.zero_le _)
      (by rw [Nat.zero_add,← h.length];exact t) _ y
  have up (k l) (u : k < z.old.1) (v : l < z.old.1)
      (p : Old.area n z.old k ⊆ Old.area n z.old l) :
      Old.area n η k ⊆ Old.area n η l :=
    fun i x => (g.zone v i).mpr (p ((g.zone u i).mp x))
  intro k l zero kl hl
  rw [g.count] at hl
  rcases o k l zero kl hl with y|⟨t,b,d,p,apart,i,a,hi⟩
  · exact Or.inl (up _ _ (kl.trans hl) hl y)
  refine Or.inr ⟨t,b,d,up _ _ (kl.trans hl) (d.trans hl) p,Set.disjoint_left.mpr ?_,
    σ.symm i,(g.zone (d.trans hl) _).mpr ?_,?_⟩
  · exact fun j x y => Set.disjoint_left.mp apart ((g.zone (d.trans hl) j).mp x)
      ((g.zone hl j).mp y)
  · exact (σ.apply_symm_apply i).symm ▸ a
  intro j y
  have b' : σ j ∈ Old.area n z.old l := (g.zone hl j).mp y
  have z : σ.symm (σ j) < σ.symm i :=
    (eq _ (prev _ hl b') i (prev _ (d.trans hl) a)).mpr (hi _ b')
  rwa [σ.symm_apply_apply] at z

end NR15.Root.Solo.Relaunch

