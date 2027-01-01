import FastLDMI.Blocking.Pipe.Tree.Group

/-! The occupied interval is the whole band, with the head slot reserved for the distinguished axis. -/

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

namespace Group

theorem order (e : X.bound ≤ N) : StrictAnti X.pos := by
  intro i j t
  rw [Fin.lt_def,pos_val e,pos_val e]
  exact Nat.add_lt_add_left (Fin.rev_lt_rev.mpr t) _

theorem via (e : X.bound ≤ N) (u : Fin N) :
    u ∈ X.band.via ↔ X.stamp ≤ u.val ∧ u.val < X.bound := by
  simp only [band,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    rw [pos_val e];unfold bound size stamp
    have := (Fin.rev i).isLt;omega
  rintro ⟨l,h⟩
  let i : Fin X.circuit.width := ⟨u.val-X.stamp,by
    unfold stamp at *;unfold bound size at h;omega⟩
  refine ⟨Fin.rev i,Fin.ext ?_⟩
  rw [pos_val e,Fin.rev_rev]
  exact Nat.add_sub_of_le l

theorem full (e : X.bound ≤ N) (i : Fin N) :
    i ∈ X.band.full ↔ X.within i := by
  rw [TF.Band.full,mem_insert,via e]
  change i = X.cap ∨ _ ↔ _
  rw [Fin.ext_iff,cap_val e]
  unfold within stamp
  have := X.positive;omega

theorem sep (e : X.bound ≤ N) : X.cap ∉ X.band.via := by
  rw [via e,cap_val e];unfold stamp;omega

theorem before (e : X.bound ≤ Y.base) (r : Y.bound ≤ N) : TF.Before X.band Y.band := by
  have a := Y.positive
  intro i m j n
  obtain ⟨_,u⟩ := (full (e.trans (a.le.trans r)) i).mp m
  obtain ⟨v,_⟩ := (full r j).mp n
  exact Fin.lt_def.mpr ((u.trans_le e).trans_le v)

end Group

end
end FastLDMI.Blocking.Tree
