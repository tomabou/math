import NR15.Tier.FdStorm
import NR15.Root.MdCycleScene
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

open NR53.Wedge.Spin.Deferred.Nested NR53.Wedge.Spin.Crop
variable {z₁ : Shelf F}


set_option maxHeartbeats 450000 in
theorem stored_over
    (h : Shelf.Ok z c r ρ π τ s Q A₀ A)
    (v : Pivot.Stored n c π s z.old D p₀ z.board.2.1)
    (f : Cargo.FirstOn s c.zone)
    (g : Macro.Migrate.Trace n s z.old z₁.old σ D p₀ p₁)
    (ord : σ = ordered n z.board.2.1)
    (pad : Padded n z₁.old)
    (fr : UpperFrame σ.toEmbedding c ξ)
    (ok : Shelf.Ok z₁ ξ (turn σ r) (turn σ ρ) (π ∘ σ) (τ ∘ σ) (s ∘ σ) P E
        (A.pull (incl F σ.toEmbedding))) :
    Pivot.Stored n ξ (π ∘ σ) (s ∘ σ) z₁.old D p₁ z₁.board.2.1 := by
  have t : Bands.colors n z.board.2.1 = s := funext h.values.color
  have col : Bands.colors n z₁.board.2.1 = s ∘ σ := funext ok.values.color
  have a := Macro.Migrate.strong fr v.strong
  have adj := g.adjacent v.cpt t
  have all : Bands.Compact n z₁.board.2.1 z₁.old := by
    refine Weave.compact (r:=true) (ρ:=turn σ ρ) (π:=π ∘ σ) (p:=τ ∘ σ)
      (Q:=P) (A₀:=E) ?_ (a.full ok.tape ok.length) ?_ ok.length a.ripe ?_
    · rw [col];exact adj
    · rw [col];exact ok.tape
    rw [col];exact ok.leaves
  refine ⟨a,Macro.Migrate.sites fr v.pair,?_,all,pad,g.short v.short,g.bound,
    g.nearby v.close,g.window v.window⟩
  rw [Macro.Migrate.zone_eq fr]
  subst σ
  exact rated_over h v.rated f g

theorem clear_over
    (g : UpperFrame σ.toEmbedding c ξ)
    (h : Clear c π s A) :
    Clear ξ (π ∘ σ) (s ∘ σ) (A.pull (incl F σ.toEmbedding)) := by
  intro i u
  have b : σ i ∉ remaining c s :=
    fun v => u (v.imp (fun j => g.full.mem.mpr j) id)
  have y := h _ b
  refine ⟨y.1,?_⟩
  apply DFunLike.ext
  intro j
  change A.val (incl F σ.toEmbedding (axis F i)) (incl F σ.toEmbedding j) = 0
  rw [incl_axis,Equiv.toEmbedding_apply,y.2]
  rfl

end NR15.Root.Solo.Relaunch

