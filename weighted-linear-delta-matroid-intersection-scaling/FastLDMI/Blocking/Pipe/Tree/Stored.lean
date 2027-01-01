import FastLDMI.Blocking.Pipe.Tree.Draw

/-! Painter preservation, extension and exact rows. -/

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

variable {p : ℕ}

theorem Support.mono (h : X.Support p) (e : p ≤ b) : X.Support b :=
  fun i y => (h i y).trans_le e

theorem draw_spec (a : Arrayed z₀ A p q) (f : X.Suits g A k) (s : X.Support p)
    (r : p ≤ X.base) (e : X.bound ≤ N) (t : q ≤ N) :
    Arrayed (X.draw z₀).value A p q ∧ X.Stored (X.draw z₀).value ∧
    (X.draw z₀).cost ≤ (N+1)*((3*TF.rate k+350)*X.size) := by
  have n := draw_keep z₀ f
  have o := n.originals r a.originals
  refine ⟨⟨o,n.depth.trans_le a.room,Physical.paint_represents f.good _ a.rep⟩,?_,
    Physical.paint_time f.good _ _ (a.room.trans t)⟩
  intro j w
  rcases mem_insert.mp w with m|m
  · exact (show j=X.cap from m).symm ▸ on_cap (o _ (s _ f.flag.active.mem))
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  rw [query,vector,known e]
  refine Physical.paint_install f.good i (address_val e i) ?_
  intro u y
  exact a.originals _ (s _ (by by_contra p;exact y ((f.flag.inside i).1 u p)))

end Group

end
end FastLDMI.Blocking.Tree
