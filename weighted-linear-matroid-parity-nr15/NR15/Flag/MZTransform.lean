import NR15.Flag.MZGather
import NR15.Flag.MZAccess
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

def seed (n : ℕ) (l w : Mem ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p : Mem ℕ) : Seed F := (((n,l,w),κ),D,p)

variable {l₁ w : Mem ℕ} (v : Code e l₁ w) (g : Needles.Bound n χ κ D p₀)
local notation "Y₀" => seed n l₁ w κ D p₀
include v g

theorem seed_flags (b : k < κ.1) (i : Fin n) :
    ((Y₀).transform.2.1.2 k).2.2.2.2 i.val = true ↔ e i ∈ Old.area n κ k := by
  obtain ⟨t,h,l,r⟩ := g.blocks.inside b
  have a : Seed.Band (Y₀).bands t k := ⟨h,l,r⟩
  have p : (Y₀).next i.val = (e i).val := v.direct i
  have grid : (Y₀).board = Needles.board n κ := rfl
  have q := g.pieces.gate h (show (e i).val < (Needles.board n κ).span from (e i).isLt)
  have u : (Y₀).board.grid (Y₀).bands t ((Y₀).next i.val) =
      (Needles.board n κ).grid D t (e i).val := by rw [p,grid];rfl
  rw [Seed.mark (Y₀) g.blocks i.isLt a (by rw [u]; exact q.1),u]
  exact (q.2.2 k l r).symm

theorem seed_column (b : k < κ.1) (i : Fin n) :
    (Y₀).transform.2.2 k i.val = κ.2.2 k (e i).val := by
  obtain ⟨t,h,l,r⟩ := g.blocks.inside b
  have a : Seed.Band (Y₀).bands t k := ⟨h,l,r⟩
  have p : (Y₀).next i.val = (e i).val := v.direct i
  have s : (Y₀).tape = κ := rfl
  have j : (Y₀).prev (κ.2.1.2 k).1 = (e.symm (Old.pin n κ k)).val := by
    rw [(g.proper b).addr]
    exact v.back _
  have q := ((Y₀).bundle.before (Y₀).depth k b).2
  change ((Y₀).bundle.record (Y₀).depth).2 k i.val = _
  rw [q]
  change store ((Y₀).bundle.sparse k) ((Y₀).prev (κ.2.1.2 k).1)
    (κ.2.2 k (κ.2.1.2 k).1) i.val = _
  rw [j]
  by_cases m : i.val = (e.symm (Old.pin n κ k)).val
  · rw [m,store_same,(g.proper b).addr,Fin.ext m,Equiv.apply_symm_apply]
  rw [store_other _ _ m]
  let L := (Y₀).bundle.edits k
  let f := fun j => κ.2.2 k ((Y₀).next j)
  have h₀ : (e i).val ≠ (κ.2.1.2 k).1 := by
    intro x
    rw [(g.proper b).addr] at x
    exact m (congrArg Fin.val (e.eq_symm_apply.mpr (Fin.ext x)))
  by_cases u : L.mem i.val
  · exact ((Bag.formed L i.val (fun _ => 0) f).1 u).trans (congrArg (κ.2.2 k) p)
  have z : κ.2.2 k (e i).val = 0 := by
    by_contra e₀
    have c := g.sound
    have d : κ.2.1.1 = n := c.width
    have r₀ : p₀ (t*κ.2.1.1+(e i).val) = k :=
      c.tracks _ h k l r _ ((e i).isLt.trans_eq d.symm) h₀ e₀
    rw [d] at r₀
    apply u
    apply (Seed.edits (z:=Y₀) g.blocks a (show i.val < (Y₀).width from i.isLt)).mpr
    rw [p]
    exact r₀
  exact ((Bag.formed L i.val (fun _ => 0) f).2 u).trans z.symm

theorem seed_trace :
    Trace n χ κ (Y₀).transform e D p₀ (Y₀).rewrite := by
  have key (k : ℕ) (b : k < κ.1) :
      ((Y₀).transform.2.1.2 k).1 = w (κ.2.1.2 k).1 ∧
      ((Y₀).transform.2.1.2 k).2.2.1 = (κ.2.1.2 k).2.2.1 ∧
      ((Y₀).transform.2.1.2 k).2.2.2.1 = (κ.2.1.2 k).2.2.2.1 := by
    unfold Seed.transform
    dsimp only
    rw [(Y₀).bundle.read (Y₀).depth k b]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨⟨rfl,fun k b i => seed_flags v g b i,fun k b => (key k b).2.2,
    fun k b => (key k b).2.1,?_,?_⟩,rfl,g,?_⟩
  · intro k b i h
    change (κ.2.1.2 k).1 = (e i).val at h
    exact (key k b).1.trans (by rw [h,v.back,Equiv.symm_apply_apply];rfl)
  · intro k b i
    change k < κ.1 at b
    change rectangle κ.1 n (Y₀).transform.2.2 k i.val =
      rectangle κ.1 n κ.2.2 k (e i).val
    rw [rectangle_in _ b i.isLt,rectangle_in _ b (e i).isLt]
    exact seed_column v g b i
  · intro k b i
    exact (Seed.address (z:=Y₀) b i.isLt).trans (by
      change p₀ (k*n+l₁ i.val) = _
      rw [v.direct])

end NR15.Flag.Macro.Migrate
