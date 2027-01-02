import NR15.Root.MdCycleReady
import NR15.Flag.MZBack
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


open NR53.Phys.Bands NR53.Branched.Reduce Wedge.Spin.Fold
namespace Trace
variable (tr : Trace n χ κ η e D p₀ p₁)
include tr

theorem short (s : Coat.Short χ κ) : Coat.Short (χ ∘ e) η := by
  intro k g l f a j
  have k₁ := g.trans_eq tr.count
  have l₁ := f.trans_eq tr.count
  rw [tr.pin k₁,tr.pin l₁,Function.comp_apply,Function.comp_apply,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply] at j
  refine s k k₁ l l₁ ?_ j
  ext i
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [←tr.zone k₁,←tr.zone l₁,a]

theorem window (g : Needles.Windowed χ κ D) : Needles.Windowed (χ ∘ e) η D := by
  intro i a b
  refine le_trans (card_le_card ?_) (g (e i) a b)
  intro t h
  obtain ⟨d,x,y,z⟩ := mem_filter.mp h
  have l : Runs.tip D t < κ.1 := tr.origin.blocks.room (mem_range.mp d)
  rw [tr.rows l] at x y
  exact mem_filter.mpr ⟨d,x,y,(tr.zone l i).mp z⟩

theorem associated {a : Slip F (Fin n)} {b : Stamp n}
    (v : Has (orderTag n η) k a) (r : AtRank n κ k b) :
    (∀ i, i ∈ a.domain ↔ e i ∈ b.1) ∧ e a.center = b.2 := by
  have d : k < κ.1 := v.valid.trans_eq tr.count
  refine ⟨fun i => (v.area i).symm.trans ((tr.zone d _).trans (by rw [← r.area];rfl)),?_⟩
  have h : e.symm (Old.pin n κ k) = a.center := Fin.ext ((tr.place d).symm.trans v.pin)
  rw [← h,e.apply_symm_apply]
  exact Fin.ext ((tr.origin.proper d).addr.symm.trans r.pin)

theorem adjacent (v : Bands.Compact n lit κ) (h : Bands.colors n lit = χ) :
    Weave.Adjacent (orderTag n η) (χ ∘ e) := by
  obtain ⟨s,vs,⟨len,q⟩,g,d⟩ := v
  rw [h] at g
  intro k a b u y i _ m f
  have p : k+1 < κ.1 := y.valid.trans_eq tr.count
  obtain ⟨x,z,t,w,l⟩ := pair_rank q (Nat.lt_succ_self k) (p.trans_eq len)
  obtain ⟨a₀,a₁⟩ := tr.associated u w
  obtain ⟨b₀,b₁⟩ := tr.associated y t
  have r := (g.pair l ((b₀ _).mp (m i)) ((a₀ _).mp i)).2
    (g.live (l.subset (by simp)) (d _ (l.subset (by simp)))).2.1 (by
      intro i h v
      obtain ⟨i,rfl⟩ := e.surjective i
      exact (a₀ _).mp (f i ((b₀ _).mpr h) v))
  rw [←a₁,←b₁] at r
  exact r.imp (fun x => e.injective x) id
end Trace
end NR15.Flag.Macro.Migrate
