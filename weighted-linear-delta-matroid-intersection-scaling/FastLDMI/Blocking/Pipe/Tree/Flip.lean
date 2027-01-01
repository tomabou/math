import FastLDMI.Blocking.Pipe.Tree.Held

/-! Buffered principal pivot, preserving the meaning of all previously stored column addresses. -/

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

def flip (θ : MM.Kernels) (q : ℕ) (z : Physical N K) (U : Finset (Fin N)) :=
  let x := flags U
  let t := Physical.pivot θ q z x.value
  Result.mk t.value (callWith 1+x.cost+callWith 4+t.cost+produce 2)

structure Flipped (A : Sq K N) (U : Finset (Fin N)) (p q : ℕ)
    (z₀ z₁ : Physical N K) (pkt : Physical.Packet K N) : Prop where
  old : Arrayed z₀ A p q
  array : Arrayed z₁ (Patch.corrected A pkt) p q
  keep : z₁.coeff = z₀.coeff
  size : pkt.size = U.card
  valid : Physical.Valid z₀ A pkt.index pkt.update
  alt : Alt (Patch.corrected A pkt)
  pivot : Pivot A U (Patch.corrected A pkt)

theorem Flipped.stored (v : Flipped A U p q z₀ z₁ pkt) (w : X.Stored z₀) :
    X.Stored z₁ := by
  intro r m j
  rw [v.keep]
  exact w _ m j

theorem flip_valid (a : Permit θ N q C) (z : Arrayed z₀ A p q)
    (x : Alt A) (h : Reg A U) (l : Below p U) (n : U.Nonempty) :
    Flipped A U p q z₀ (flip θ q z₀ U).value.1 (flip θ q z₀ U).value.2 := by
  have t : z₀.Units (flags U).value := by
    unfold Physical.Units
    rw [flags_value]
    exact fun i j m => z.originals j (l _ m) i
  have r : Reg A (mask (flags U).value) := by rwa [flags_value]
  have v := Physical.pivot_ok a (by rwa [flags_value] : (mask (flags U).value).Nonempty)
    z.room z.rep t r
  have k := v.swap
  have e := MM.Schur.pivot_alt x r k
  have b := v.chosen.card
  rw [flags_value] at b k
  simp only [flip]
  refine ⟨z,⟨?_,v.capacity,v.output⟩,v.input,b,v.factors,e,k⟩
  intro i m j
  rw [v.input]
  exact z.originals i m j

end
end FastLDMI.Blocking.Tree
