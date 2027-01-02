import NR15.Flag.GlassRow
import NR15.Tier.FaRecall
import NR53.WideLabUpperLocalPair

/-! From one first-contact array to a valid stored header at every slot.
A pair already read belongs to a child, where the cross form vanishes. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

theorem samePair (e : α.Pairs (localName r)) (x : a₀ ∈ α.zone)
    (q : r a₀ = r b₀) : α.together a₀ b₀ := by
  induction α with
  | void => exact False.elim x
  | pair j i =>
    refine ⟨x,e.2.2 b₀ (q.symm.trans ?_)⟩
    rcases (show a₀ = j ∨ a₀ = i from x) with y|y
    · rw [y];exact e.1
    rw [y];exact e.2.1
  | merge _ _ u v =>
    rcases x with a|b
    · exact .inl (u e.1 a)
    exact .inr (v e.2 b)
  | stretchBy _ _ h => exact Spin.Structure.member (h e x)

theorem sameZone (e : Labels r ρ c) (x : a₀ ∈ c.zone)
    (q : r a₀ = r b₀) : c.full.together a₀ b₀ := by
  induction c with
  | real => exact samePair e x q
  | cut => exact ⟨x,((e a₀ x).2 b₀).mpr q.symm⟩
  | merge _ _ u v =>
    rcases x with a|b
    · exact .inl (u e.1 a)
    exact .inr (v e.2 b)
  | rise _ _ h => exact Spin.Structure.member (h e x)

structure Reading (n : ℕ) (z : Glass.Form F) (r : Fin n → Fin n) (w : Fin n → Bool) : Prop where
  width : z.width = n
  few : z.rows ≤ n
  side : w = rowBits n z.rows
  rows : ∀ i : Fin n, z.root i.val = (r i).val
  order : Ordered z.width z.tape

namespace Reading
variable (v : Reading n z r w)
include v

theorem stored (m : t ≤ z.tape.1)
    (e : recall r z.tape w z.cross t L A)
    (same : ∀ i ∈ L, ∀ j ∈ L, r i = r j → A.val (axis F i) (axis F j) = 0)
    (prior : ∀ i ∈ L, ∀ j ∈ L, (orderTag n z.tape).Seen t i j →
      A.val (axis F i) (axis F j) = 0) :
    StoredAt n z.rows z.blocks t L A := by
  intro i x b j y
  have g : w i = true := by simp [v.side,rowBits,b]
  have l : z.rows ≤ z.width := v.few.trans_eq v.width.symm
  rw [Glass.Form.read v.order l m b (j.isLt.trans_eq v.width.symm)]
  by_cases h : j.val < z.rows
  · rw [ite_eq_left h,ite_eq_right (fun t => t.1.not_gt h)]
  rw [ite_eq_right h]
  have k : w j = false := by simp [v.side,rowBits,h]
  by_cases d : r i = r j
  · rw [ite_eq_right (fun t => t.2.1 (by rw [v.rows,v.rows,d])),same _ x _ y d]
  by_cases a : (orderTag n z.tape).Seen t i j
  · obtain ⟨a₁,a₂,a₃⟩ := a
    rw [ite_eq_right (fun t => t.2.2 a₁ a₂ a₃),prior _ x _ y ⟨a₁,a₂,a₃⟩]
  rw [ite_eq_left]
  · exact e i x g j y k d (fun s p q => a ⟨_,p,q⟩)
  refine ⟨le_of_not_gt h,?_,fun _ p q => a ⟨_,p,q⟩⟩
  rw [v.rows,v.rows]
  exact fun e => d (Fin.ext e)

theorem lower (b : Spin.Routed (orderTag n z.tape) (recall r z.tape w z.cross)
    h₀ t α π τ s Q A₀) (p : α.Pairs (localName r)) (d : (orderTag n z.tape).Fresh t α.zone) :
    Spin.Routed (orderTag n z.tape) (StoredAt n z.rows z.blocks) h₀ t α π τ s Q A₀ := by
  induction b with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge h _ y a b =>
    exact .merge (a p.1 (d.sub Set.subset_union_left)) (b p.2 (d.next y h.kept.taped.span)) y
  | raise g h a b c e m k l u f q ih =>
    refine .raise (ih p d) h a b c e m k l u f (v.stored f.valid.le q ?_ ?_)
    · exact fun i x j _ y => m _ _ (samePair p x y)
    exact fun i x j _ y => m _ _ (g.kept.taped.past d x y)
  | adjust _ a b h => exact .adjust (h p d) a b

theorem upper (b : Upper.Routed (orderTag n z.tape) (recall r z.tape w z.cross)
    h₀ t c ρ π τ s Q A₀) (p : Labels r ρ c) (d : (orderTag n z.tape).Fresh t c.zone) :
    Upper.Routed (orderTag n z.tape) (StoredAt n z.rows z.blocks) h₀ t c ρ π τ s Q A₀ := by
  induction b with
  | real h => exact .real (v.lower h p d)
  | cut a b c q e => exact .cut a b c q e
  | merge h _ y a b =>
    exact .merge (a p.1 (d.sub Set.subset_union_left)) (b p.2 (d.next y h.kept.taped.span)) y
  | raise g h a b c e m k l u f q ih =>
    refine .raise (ih p d) h a b c e m k l u f (v.stored f.valid.le q ?_ ?_)
    · exact fun i x j _ y => m _ _ (sameZone p x y)
    exact fun i x j _ y => m _ _ (g.kept.taped.past d x y)
  | adjust _ a b h => exact .adjust (h (p.congr (fun _ x => (b _ x).2.2.2.symm)) d) a b

end Reading
end NR15.Flag.Glass
