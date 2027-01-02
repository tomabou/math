import NR15.Flag.VirtualEligible
import NR15.Flag.VirtualCompact
import NR15.Root.MdSplitKit
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ p : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}


open NR15.Root.Mid NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Ledger.Masks NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open Lens
variable [NeZero n] {Y : Set (Fin n)} {a : ℕ}
    {x : Shelf F} {u₀ : Fin n → Fin n} {J : Wedge.Form F (Fin n → F)}
    {D D₀ : Postorder.Split.Table} {p₀ : Mem ℕ}

local notation "colors₀" => Lens.tone z n
local notation "z₁" => Lens.activeTape z r
local notation "z₂" => Lens.coldTape z r
variable (v : Lens.Ready z r c d I θ π₁ τ Q A)
    (u : Overlay n μ (Lens.tape z) π π₁ f I)
    (s : Shelf.Ok x d u₀ θ π₁ τ (Lens.tone z n) Q A J)
    (g : Tilt.Kit n N H a b M d θ π₁ (Lens.tone z n) (Lens.tape z) D p₀ (Lens.bits z))
    (old : Phys.Bands.Compact n (Lens.bits z) μ)
    (ballot : Weave.Rated n μ Y π) (q : ∀ k < μ.1, Old.pin n μ k ∈ Old.area n μ k)

include v g in
theorem entire : Reduce.Peel.Wide n (Lens.tape z) := by
  intro k h
  exact g.strong.wide v.tape k (Nat.zero_le _) (by rw [zero_add,← v.depth];exact h)

include v g in
theorem branches (i : vertices I) : ¬Fold.Tiny (tree d I i).zone := by
  have b : i.val < 0+d.nodes := (v.queries.narrow _ i.property).trans_eq
    (v.depth.trans (zero_add _).symm)
  have t := g.strong.wide v.tape i.val (Nat.zero_le _) b
  have y : {j | (orderTag n (Lens.tape z)).zone i.val j} = (tree d I i).zone :=
    Set.ext fun _ => v.name i.property
  rwa [y] at t

include v u s g old ballot q in
theorem cold_and_hot :
    Phys.Bands.Compact n (Lens.bits z) (Lens.activeTape z r) ∧ Phys.Bands.Compact n (Lens.bits z) (Lens.coldTape z r) ∧
      Weave.Rated n (Lens.coldTape z r) c.hidden π₁ := by
  obtain ⟨tickets,h⟩ := v.freeze.canonical.lock v.tape v.odd
  have h : loaded z r c d I θ π₁ τ Q A tickets := h
  obtain ⟨π',ρ',fr⟩ := Freeze.exists_form h
  have l : CutList (univ.toList : List (vertices I)) :=
    ⟨nodup_toList _,fun _ => by simp⟩
  obtain ⟨e₁,P,G,y,y₁,y₂,_,a₁,k,_,_⟩ := v.hibernation h s fr l
  have sign (i) : signs (Lens.tone z n) i = 1 ∨ signs (Lens.tone z n) i = -1 := by
    rw [signs]; split <;> simp
  have a := h.saved s.uniform v.odd
  obtain ⟨P',G',_,op,_,_,_,_⟩ := h.active a.fresh fr (fun i _ => h.closed fr i) v.odd v.walk
  have f := h.durable s.leaves s.lasting sign (fun i _ => branches v g i) fr
    (fun i _ => h.closed fr i)
  have cold := distinct_cold v u
  have hot := split_hot v u
  refine ⟨u.compact hot old (v.agrees _) (entire v g) op v.length (h.layout.ripe v.ripe) f.1,
    u.compact cold old (v.agrees _) (entire v g) (y.kept fr v.odd) y₂ k a₁.leaves,?_⟩
  rw [← y₁]
  exact Eligible.inherited_for (y.kept fr v.odd) y₂ g.bound.tape.pivot
    (v.retains h) (cold_enough v u ballot q) (v.agrees _)

include v u s g old ballot q in
theorem kit (h : NR15.Coat.Short (Lens.tone z n) μ)
    (t : Slice.Relaxed n μ (Lens.tone z n) D₀ (Weave.marked N H b (Lens.tone z n) μ) (M*M))
    (k : D.1+1 ≤ 100 * Fintype.card {i // (Lens.tone z n) i = true}+10) :
    Lens.SplitKit n N H a b M c d I θ π₁ τ Q A z r D p₀ := by
  obtain ⟨l,r₀,f₀⟩ := cold_and_hot v u s g old ballot q
  refine ⟨g,l,r₀,f₀,?_,?_,?_,?_⟩
  · intro π' ρ' Q' A' tickets h₁ e w y p₁ p₂
    exact Eligible.initial_for w v.length g.bound.tape.pivot (v.warms h₁ e)
      (hot_enough v u ballot q) (v.agrees _) p₁ p₂
  · rw [show z.activeTape r = _ from v.agrees (z.kept r)]
    exact u.short (split_hot v u) g.bound.tape.pivot h
  · rw [show z.coldTape r = _ from v.agrees (z.rest r)]
    exact u.short (distinct_cold v u) g.bound.tape.pivot h
  rcases t with p|⟨b₀,_⟩
  · left
    rw [show z.coldTape r = _ from v.agrees (z.rest r)]
    exact u.depth (distinct_cold v u) (Nat.mul_pos g.room.active g.room.active) p
  exact .inr ⟨b₀,k.trans b₀⟩

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry

