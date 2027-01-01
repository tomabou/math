import FastLDMI.Tier.Expose.Guard

/-! # A depth-limited opening never spends a sealed packet -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q p : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


theorem ordinary (w : Opened (policy s) x a b h l z) (p : z.frame = none) :
    z.origin = h ∧ z.inner = x.bank ∧ ¬Pinned x.bank (x.part h) h ∧
      x.nodes h = .fork l z.row z.below.toBed z.below.nodes := by
  cases w.disk with
  | ordinary t u => exact ⟨rfl,rfl,u,t⟩
  | packet => contradiction

theorem stored_bank (w : Opened (policy s) x a b h l z) (p : z.frame = none) :
    Batch.SameBank All x.bank (descend x h l z).bank := by
  intro i _
  change (restoreBank x h z.inner).owner i = _ ∧ (restoreBank x h z.inner).read i = _ ∧
    (restoreBank x h z.inner).under i = _
  rw [(ordinary w p).2.1]
  simp [restoreBank,Bin.owner,Bin.read,Bin.under]

theorem inside_nodes (w : Opened (policy s) x a b h l z) (e : x.m i = h) :
    (descend x h l z).nodes (z.below.m i) = z.below.nodes (z.below.m i) := if_pos (w.sub e)

theorem outside_nodes (w : Opened (policy s) x a b h l z) (e : x.m i ≠ h) :
    (descend x h l z).nodes (x.m i) = x.nodes (x.m i) :=
  if_neg (show x.m (x.m i) ≠ h by rwa [w.valid.fixed])

theorem safe_below (w : Opened (policy s) x a b h l z) (p : z.frame = none) (u : Safe δ x) :
    Safe δ (descend x h l z) := by
  intro i
  refine ((stored_bank w p).sub (D:=_) (fun _ _ => trivial)).guard ?_
  by_cases e : x.m i = h
  · have t := u i
    obtain ⟨_,_,d,k⟩ := ordinary w p
    rw [e,k] at t
    rw [w.inside e,new_m e,inside_nodes w e,
      show (descend x h l z).depth i = x.depth i+l from if_pos e,←sub_sub]
    exact t.below d _ e
  rw [w.outside e,old_m e,outside_nodes w e,
    show (descend x h l z).depth i = x.depth i from if_neg e]
  exact u i

theorem trim_below (w : Opened (policy s) x a b h l z) (p : z.frame = none) (u : Trim m x) :
    Trim m (descend x h l z) :=
  Tier.Proper.read (show Tier.Proper m x from u) w

theorem readable (w : Opened (policy s) x a b h l z) (p : z.frame = none)
    (u : Flux.Readable (Service.toDepth m s) x i) :
    Flux.Readable (Service.toDepth m s) (descend x h l z) i := by
  obtain ⟨a,d⟩ := u
  refine ⟨((stored_bank w p).owner (i:=i) trivial).trans a,?_⟩
  by_cases e : x.m i = h
  · rw [Rewrite.cell,e,(ordinary w p).2.2.2,Flux.Path] at d
    rw [Rewrite.cell,w.inside e,new_m e,inside_nodes w e,
      show (descend x h l z).depth i = x.depth i+l from if_pos e]
    exact d.2
  rw [Rewrite.cell,w.outside e,old_m e,outside_nodes w e,
    show (descend x h l z).depth i = x.depth i from if_neg e]
  exact d
end
end FastLDMI.Tier.Expose
