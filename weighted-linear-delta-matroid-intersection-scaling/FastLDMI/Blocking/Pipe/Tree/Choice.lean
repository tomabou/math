import FastLDMI.Blocking.Pipe.Tree.RestorePath

/-! The local correctness objective. Terminals and ordinary paired axes have separate masks. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

variable {s : Sheet N} {items : List (Record N K)}

structure Response (g : Fin N → Fin N) (A : Sq K N) (S R : Finset (Fin N))
    (goal : ℕ) (T D : Finset (Fin N)) (gain : ℕ) : Prop where
  terminals : T ⊆ S
  inside : D ⊆ R
  pairs : Whole g D
  reg : Reg A (T ∪ D)
  count : T.card = 2*gain
  ceiling : gain ≤ goal
  maximal : ∀ F ⊆ S, ∀ W ⊆ R, T ⊆ F → D ⊆ W → Whole g W → Reg A (F ∪ W) →
    (gain < goal ∨ F = T) → F = T ∧ W = D

theorem Response.empty (e : Arms.Clean g A R) (S : Finset (Fin N)) :
    Response g A S R 0 ∅ ∅ 0 := by
  refine ⟨empty_subset _,empty_subset _,Whole.empty _,?_,rfl,le_rfl,?_⟩
  · rw [empty_union];exact reg_empty _
  intro F _ D d _ _ w h z
  obtain rfl := z.resolve_left (Nat.lt_irrefl _)
  rw [empty_union] at h
  exact ⟨rfl,e.none _ d w h⟩

theorem Protect.transfer (h : Protect g A S R U) (w : Response g A S U ℓ T H m) :
    Response g A S R ℓ T H m := by
  refine ⟨w.terminals,w.inside.trans h.sub,w.pairs,w.reg,w.count,w.ceiling,?_⟩
  intro F u L t
  exact fun a d v e => w.maximal F u L (h.safe F u L t v e) a d v e

end
end FastLDMI.Blocking.Tree
