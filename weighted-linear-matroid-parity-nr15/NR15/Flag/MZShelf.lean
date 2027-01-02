import NR15.Flag.MZAccess
import NR15.Flag.MZLayout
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

open Wedge.Spin.Crop
variable {l₁ w : Mem ℕ}

def grid (n d : ℕ) (l : Mem ℕ) (U : Grid F) : Grid F :=
  rectangle d n (fun i j => U (l i) (l j))

def shelf (n d : ℕ) (l w : Mem ℕ) (z : Shelf F) (η : Replace.Packet F) : Shelf F :=
  ((((n,Retie.lit n d,grid n d l z.board.2.2),tab 0 n fun i => z.fee (l i)),η),
    labels n l w z.owner,badge n l z.cut)

namespace Code
variable (v : Code e l₁ w) (y₁ : χ ∘ e = rowBits n d)
include v y₁

theorem grid_eq (U : Grid F) (i j : Fin n) (x : χ (e i) = true) :
    grid n d l₁ U i.val j.val = U (e i).val (e j).val := by
  have t : i.val < d := of_decide_eq_true ((congrFun y₁ i).symm.trans x)
  rw [grid,rectangle_in _ t j.isLt,v.direct,v.direct]

theorem image : Slice.Image e.toEmbedding χ f V (grid n d l₁ V) :=
  fun i j a _ _ => v.grid_eq y₁ _ i j a

theorem table {K : Matrix (Fin n) (Fin n) F} (val : Flip.Encodes z.board K χ) :
    Flip.Encodes (shelf n d l₁ w z η).board (K.submatrix e e) (χ ∘ e) := by
  refine ⟨rfl,fun i => congrFun ((Retie.lit_bits n d).trans y₁.symm) i,?_,
    val.alt.pull e,val.graded.sub e⟩
  intro i j a
  exact (v.grid_eq y₁ _ i j a).trans (val.row _ _ a)

theorem physical {K : Matrix (Fin n) (Fin n) F}
    (v₀ : Match.Lined χ (Slice.lowTable κ lit N H lo K) U)
    (g : Trace n χ κ η e D p₀ p₁) (a : Bands.colors n lit = χ) :
    Match.Lined (χ ∘ e) (Slice.lowTable η (Retie.lit n d) N H lo (K.submatrix e e))
      (grid n d l₁ U) := by
  rw [g.low (lit:=lit) (by rw [Retie.lit_bits,a,y₁])]
  exact fun i j b => (v.grid_eq y₁ _ i j b).trans (v₀ _ _ b)
end Code

set_option maxHeartbeats 1500000 in
theorem bring (v : Code e l₁ w) (y₁ : χ ∘ e = rowBits n d)
    (g : Trace n χ z.old η e D p₀ p₁)
    (u₀ : Shelf.Ok z c f ρ π τ χ Q A₀ A) (y₀ : Shelf.Seen z V c f ρ π τ χ Q A₀ A) :
    let z₁ := shelf n d l₁ w z η
    let V₁ := grid n d l₁ V
    ∃ ξ P E, UpperFrame e.toEmbedding c ξ ∧ Tracks e.toEmbedding A₀ E ∧
      Projects e.toEmbedding Q P ∧
      Shelf.Ok z₁ ξ (turn e f) (turn e ρ) (π ∘ e) (τ ∘ e) (χ ∘ e) P E
        (A.pull (incl F e.toEmbedding)) ∧
      Shelf.Seen z₁ V₁ ξ (turn e f) (turn e ρ) (π ∘ e) (τ ∘ e) (χ ∘ e) P E
        (A.pull (incl F e.toEmbedding)) := by
  have l : c.zone ⊆ Set.range e.toEmbedding := fun i _ => e.surjective i
  obtain ⟨ξ,P,E,fr,tr,pr,up,top,kept,len,uni,dir,bla,lab,lea,las,mat⟩ :=
    Slice.reindex (r':=turn e f) (ρ':=turn e ρ) y₀.upper y₀.top u₀.length u₀.uniform
      u₀.direct u₀.openAt u₀.labels u₀.leaves u₀.lasting g.slots l (v.image y₁)
      (fun i => e.apply_symm_apply _) (fun i _ => e.apply_symm_apply _)
  refine ⟨ξ,P,E,fr,tr,pr,⟨rfl,kept,len,uni,dir,bla,?_,?_,?_,?_,?_,lab,lea,las,?_⟩,up,top⟩
  · rw [mat]
    exact v.table y₁ u₀.values
  · intro i
    change tab 0 n (fun j => z.fee (l₁ j)) i.val = π (e i)
    rw [tab_in _ _ i.isLt,v.direct,u₀.fees]
  · intro i
    change labels n l₁ w z.owner i.val = _
    rw [v.labels_eq,u₀.names,v.back]
    rfl
  · intro i
    change badge n l₁ z.cut i.val = true ↔ _
    rw [badge,tab_in _ _ i.isLt,v.direct,u₀.virtual]
    exact fr.hidden.symm
  · intro i; simp [turn,u₀.fixed]
  · intro i h
    exact (congrArg e.symm (u₀.scope _ (mt fr.full.mem.mpr h))).trans (e.symm_apply_apply _)

end NR15.Flag.Macro.Migrate
