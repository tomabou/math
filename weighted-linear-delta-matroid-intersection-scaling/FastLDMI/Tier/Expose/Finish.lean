import FastLDMI.Tier.Expose.Cost

/-! # Completion of the physical-to-algebraic old snapshot -/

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


open WeakPrice

def endPoint (x : Traverse.State V K) (A : Matrix V V K) : Point V K :=
  ⟨x.m,x.q,A⟩

theorem assemble (b : Tiny.Quote m s R P Q Y u L D J)
    (z : Tiny.Roots m δ P Q Y (blank y) M D J)
    (p : Summary s P y M es (beginFrom u Y) L A X) (reads : Matrix V V K) :
    ∃ ξ : Base V K, ξ.P = P ∧ ξ.Q = Q ∧ ξ.bank = Y ∧ ξ.low = blank y ∧ ξ.L = M ∧
      ξ.full = completed u A X ∧ ξ.reads = reads ∧ ξ.top = endPoint (beginFrom u Y) A ∧
      ξ.cross = X ∧ Original ξ u L ∧ RestorePrice.Budgeted ξ s := by
  have h := b.cache
  have a : Alt u.B := ⟨fun i => h.diag i trivial,fun i j => h.skew i j trivial trivial⟩
  have w : Between u.m u.B := fun _ _ d => by_contra fun n =>
    h.border _ _ trivial trivial n d
  have t : Aligned u.m A := p.track.aligned
  have r : Sectional.diagonal u.m (completed u A X) = X := combine w t p.aligned
  have y₀ : Prefix (blank y) P.mate (Sectional.diagonal u.m (completed u A X))
      (endPoint (beginFrom u Y) A) := by
    rw [r,Prefix,show (endPoint (beginFrom u Y) A).m = (beginFrom u Y).m from rfl,whole p.aligned]
    exact p.track
  have q : Q.offset = P.offset := by rw [b.changes];rfl
  have i (j : V) : P.pay j ≤ Q.pay j := by rw [b.increase.price];split <;> omega
  let ξ : Base V K :=
    ⟨P,Q,Y,blank y,M,completed u A X,reads,endPoint (beginFrom u Y) A,z.cache,
      z.increase.same,q,i,next_alt a p.alt _,next_between w t p.between p.track.merge,y₀⟩
  have c : ξ.cross = X := r
  refine ⟨ξ,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,c,⟨h,rfl,rfl,p.single,?_,?_⟩,?_⟩
  · rw [c];exact p.law
  · rw [remainder,← Base.cross,c];exact completed_back _ p.track.unit _
  rw [RestorePrice.Budgeted,c]
  exact p.slack

theorem Path.valid (p : Path s P y M es x L) :
    ∃ a b, Traverse.Valid (policy s) x a b := by
  cases p with
  | nil w _ => exact ⟨_,_,w⟩
  | snoc _ o => exact ⟨_,_,o.opened.valid⟩

theorem Path.summary (p : Path s P y M es x L) :
    ∃ A X, Summary s P y M es x L A X := by
  induction p with
  | nil w c => exact ⟨_,_,empty w c⟩
  | snoc p o ih =>
    obtain ⟨A,X,z⟩ := ih
    obtain ⟨_,_,w⟩ := p.valid
    exact ⟨_,_,o.advance w z⟩
end
end FastLDMI.Tier.Expose
