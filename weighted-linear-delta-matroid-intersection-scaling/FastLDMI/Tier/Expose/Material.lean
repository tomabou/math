import FastLDMI.Tier.Expose.Summary

/-! # Identifying the factors of a stream with no mandatory auxiliaries -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


open Polar.Frontier

theorem read_core {G : Grid V U K} (p : Pull G ∅ (Polar.basis A * slide X)) :
    -core G = X := by
  apply Matrix.ext_of_mulVec_single
  intro i
  suffices ∀ v : V → K, (-core G) *ᵥ v = X *ᵥ v from this _
  intro v
  let x := Sum.elim v (-(X *ᵥ v))
  have h : mom ((Polar.basis A * slide X) *ᵥ x) = 0 := by
    rw [← mulVec_mulVec,basis_mv,(slide_part ..).2]
    change (A⁻¹)ᵀ *ᵥ (X *ᵥ v + -(X *ᵥ v)) = 0
    rw [add_neg_cancel,mulVec_zero]
  obtain ⟨t,y⟩ := (p.solution x).mp h
  have z := y.empty
  subst t
  have w : core G *ᵥ v = -(X *ᵥ v) := funext fun i => (core_mv _ x i).symm.trans (y.phys i)
  rw [neg_mulVec,w,neg_neg]

theorem all_span (e : V ≃ Fin n) : Span All e.symm :=
  ⟨e.symm.injective,fun _ => trivial,fun j _ => ⟨e j,e.symm_apply_apply _⟩⟩

theorem all_linear (A : Matrix V V K) : Split All All A :=
  fun _ _ _ => Iff.rfl

theorem all_doubled (L : Polar.Change V K) : Split (lift All) (lift All) L :=
  fun _ _ _ => by rw [lift_eq,lift_eq];exact Iff.rfl

theorem move (e : V ≃ Fin n) (k : s₀.frame = none) (r : Stream.Good s₀) :
    Stream.motion e s₀ = block e.symm (arrow s₀) := by
  rw [Stream.motion,Stream.primary,k,Matrix.one_mul,arrow,
    sub_fuse (all_span e) (e.symm_apply_apply _) (all_linear _) r.row]
  rfl

theorem chain (e : V ≃ Fin n) (g : ∀ u ∈ es, Stream.Good u)
    (w : ∀ u ∈ es, u.frame = none) (j : ℕ) (l : j ≤ es.length) :
    Stream.chain e es.get j l = block e.symm (product (es.take j)) := by
  induction j with
  | zero =>
    rw [Stream.chain,List.take_zero]
    exact (restrict_one (span_lift (all_span e))).symm
  | succ j ih =>
    rw [Stream.chain,ih,move e (w _ (List.get_mem es ⟨j,l⟩)) (g _ (List.get_mem es _)),
      List.take_succ_eq_append_getElem (show j < es.length from l),product,product,
      List.foldl_append,List.foldl_cons,List.foldl_nil,block_mul (all_span e) (all_doubled _)]
    rfl
end
end FastLDMI.Tier.Expose
