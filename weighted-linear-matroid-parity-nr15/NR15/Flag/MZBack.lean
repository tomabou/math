import NR15.Flag.MZShelf
import NR15.Flag.MZTransform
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

/-- A row-major table is filled first, then whole rows are permuted. -/
def aligned (n d : ℕ) (l : Mem ℕ) (U : Grid F) :=
  rectangle d n (fun i j => U i (l j))

def ungrid (n d : ℕ) (l : Mem ℕ) (U : Grid F) :=
  tab (fun _ => (0:F)) n fun i => aligned n d l U (l i)

def rear (n d : ℕ) (l w : Mem ℕ) (z : Shelf F) (η : Replace.Packet F) : Shelf F :=
  ((((n,badge n l (Retie.lit n d),ungrid n d l z.board.2.2),tab 0 n fun i => z.fee (l i)),η),
    labels n l w z.owner,badge n l z.cut)

namespace Code
variable (v : Code e l₁ w)
include v

theorem tint (d : ℕ) :
    Bands.colors n (badge n l₁ (Retie.lit n d)) = rowBits n d ∘ e := by
  funext i
  change badge n l₁ (Retie.lit n d) i.val = rowBits n d (e i)
  rw [badge,tab_in _ _ i.isLt,v.direct]
  exact congrFun (Retie.lit_bits n d) (e i)

theorem ungrid_eq (U : Grid F) (i j : Fin n) (x : rowBits n d (e i) = true) :
    ungrid n d l₁ U i.val j.val = U (e i).val (e j).val := by
  have t : (e i).val < d := of_decide_eq_true x
  rw [ungrid,tab_in _ _ i.isLt,v.direct,aligned,rectangle_in _ t j.isLt,v.direct]

theorem unimage : Slice.Image e.toEmbedding (rowBits n d) f V (ungrid n d l₁ V) :=
  fun i j a _ _ => v.ungrid_eq _ i j a

theorem untable {K : Matrix (Fin n) (Fin n) F}
    (val : Flip.Encodes z.board K (rowBits n d)) :
    Flip.Encodes (rear n d l₁ w z η).board (K.submatrix e e) (rowBits n d ∘ e) := by
  refine ⟨rfl,fun i => congrFun (v.tint d) i,?_,val.alt.pull e,val.graded.sub e⟩
  intro i j a
  exact (v.ungrid_eq _ i j a).trans (val.row _ _ a)
end Code

set_option maxHeartbeats 1500000 in
theorem send_back (v : Code e l₁ w)
    (g : Trace n (rowBits n d) z.old η e D p₀ p₁)
    (u₀ : Shelf.Ok z c f ρ π τ (rowBits n d) Q A₀ A) (y₀ : Shelf.Seen z V c f ρ π τ (rowBits n d) Q A₀ A) :
    let z₁ := rear n d l₁ w z η
    let V₁ := ungrid n d l₁ V
    ∃ ξ P E, UpperFrame e.toEmbedding c ξ ∧ Tracks e.toEmbedding A₀ E ∧
      Projects e.toEmbedding Q P ∧
      Shelf.Ok z₁ ξ (turn e f) (turn e ρ) (π ∘ e) (τ ∘ e) ((rowBits n d) ∘ e) P E
        (A.pull (incl F e.toEmbedding)) ∧
      Shelf.Seen z₁ V₁ ξ (turn e f) (turn e ρ) (π ∘ e) (τ ∘ e) ((rowBits n d) ∘ e) P E
        (A.pull (incl F e.toEmbedding)) := by
  have l : c.zone ⊆ Set.range e.toEmbedding := fun i _ => e.surjective i
  obtain ⟨ξ,P,E,fr,tr,pr,up,top,kept,len,uni,dir,bla,lab,lea,las,mat⟩ :=
    Slice.reindex (r':=turn e f) (ρ':=turn e ρ) y₀.upper y₀.top u₀.length u₀.uniform
      u₀.direct u₀.openAt u₀.labels u₀.leaves u₀.lasting g.slots l (v.unimage)
      (fun i => e.apply_symm_apply _) (fun i _ => e.apply_symm_apply _)
  refine ⟨ξ,P,E,fr,tr,pr,⟨rfl,kept,len,uni,dir,bla,?_,?_,?_,?_,?_,lab,lea,las,?_⟩,up,top⟩
  · rw [mat]
    exact v.untable u₀.values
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



structure Pass (n d lo N H : ℕ) [NeZero n] (z : Shelf F) (V U : Grid F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ)
    (c : Upper (Fin n)) (f ρ : Fin n → Fin n) (π τ : Fin n → ℤ)
    (Q : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Wedge.Form F (Fin n → F)) (e : Fin n ≃ Fin n) (l w : Mem ℕ) : Prop where
  ok : Shelf.Ok z c f ρ π τ (rowBits n d) Q A₀ A
  seen : Shelf.Seen z V c f ρ π τ (rowBits n d) Q A₀ A
  bound : Needles.Bound n (rowBits n d) z.old D p₀
  tint : Bands.colors n z.board.2.1 = rowBits n d
  grid : NR15.Root.Match.Lined (rowBits n d)
    (Slice.lowTable z.old z.board.2.1 N H lo (topForm A A₀)) U
  code : Code e l w
  count : z.old.1 ≤ 10*n
  room : 13*(n+1) ≤ N
  runs : D.1 + 1 ≤ H*H
  cap : d ≤ n
  rows : d ≤ H*H

theorem Pass.back (v : Pass n d lo N H z V U D p₀ c f ρ π τ Q A₀ A e l₁ w) :
    let a := seed n l₁ w z.old D p₀
    let z₁ := rear n d l₁ w z a.transform
    let χ := rowBits n d ∘ e
    Trace n (rowBits n d) z.old a.transform e D p₀ a.rewrite ∧
    ∃ ξ P E, UpperFrame e.toEmbedding c ξ ∧ Tracks e.toEmbedding A₀ E ∧
      Projects e.toEmbedding Q P ∧
      Shelf.Ok z₁ ξ (turn e f) (turn e ρ) (π ∘ e) (τ ∘ e) χ P E
        (A.pull (incl F e.toEmbedding)) ∧
      Shelf.Seen z₁ (ungrid n d l₁ V) ξ (turn e f) (turn e ρ) (π ∘ e) (τ ∘ e) χ P E
        (A.pull (incl F e.toEmbedding)) ∧
      Match.Lined χ (Slice.lowTable z₁.old z₁.board.2.1 N H lo
        (topForm (A.pull (incl F e.toEmbedding)) E)) (ungrid n d l₁ U) := by
  have g := seed_trace v.code v.bound
  obtain ⟨ξ,P,E,a,b,h,u,j⟩ := send_back v.code g v.ok v.seen
  refine ⟨g,ξ,P,E,a,b,h,u,j,?_⟩
  unfold topForm
  rw [b.physical]
  have p : Bands.colors n (badge n l₁ (Retie.lit n d)) = Bands.colors n z.board.2.1 ∘ e :=
    by rw [v.tint]; exact v.code.tint d
  change Match.Lined (rowBits n d ∘ e) (Slice.lowTable
    (seed n l₁ w z.old D p₀).transform (badge n l₁ (Retie.lit n d)) N H lo
      ((topForm A A₀).submatrix e e)) (ungrid n d l₁ U)
  rw [g.low p]
  exact fun i j b => (v.code.ungrid_eq _ i j b).trans (v.grid _ _ b)

end NR15.Flag.Macro.Migrate
