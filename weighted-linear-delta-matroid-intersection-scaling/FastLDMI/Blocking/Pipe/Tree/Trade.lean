import FastLDMI.Blocking.Pipe.Tree.Choice

/-! Extending a successful principal pivot is equivalent to solving the remaining problem. -/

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

structure Trade (g : Fin N → Fin N) (A : Sq K N) (S R T D : Finset (Fin N))
    (B : Sq K N) : Prop where
  before : Alt A
  after : Alt B
  clash : Disjoint S R
  terms : T ⊆ S
  inside : D ⊆ R
  count : T.card = 2
  whole : Whole g D
  pivot : Pivot A (T ∪ D) B

namespace Trade
variable {D' : Finset (Fin N)}
variable (cert : Trade g A S R T D' B)
include cert

theorem residue : R \ (T ∪ D') = R \ D' := by
  have h := cert.clash.mono_left cert.terms
  ext i
  simp only [mem_sdiff,mem_union]
  have p : i ∈ R → i ∉ T := fun y => disjoint_right.mp h y
  tauto

theorem transport (m : U ⊆ S \ T) (d : H ⊆ R \ D') :
    Reg B (U ∪ H) ↔ Reg A ((T ∪ U) ∪ (D' ∪ H)) := by
  have h : Disjoint (T ∪ D') (U ∪ H) := by
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨disjoint_right.mpr (fun _ r => (mem_sdiff.mp (m r)).2),
      cert.clash.mono cert.terms (d.trans sdiff_subset)⟩,
      cert.clash.symm.mono cert.inside (m.trans sdiff_subset),
      disjoint_right.mpr (fun _ r => (mem_sdiff.mp (d r)).2)⟩
  rw [cert.pivot.reg cert.before cert.after,symmDiff_eq_union h,
    show T ∪ D' ∪ (U ∪ H) = T ∪ U ∪ (D' ∪ H) by ext;simp;tauto]

theorem disjoint : Disjoint T D' := cert.clash.mono cert.terms cert.inside

end Trade

end
end FastLDMI.Blocking.Tree
