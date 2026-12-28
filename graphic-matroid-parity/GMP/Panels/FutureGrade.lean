import GMP.Panels.FutureState

namespace GMP.Panels.Shell

open UMP UMP.HI UMP.HI.Face.Stair UMP.Shell.Chain
open Matrix Finset Sum UMP.Augment UMP.Dictionary GMP.Certificate
open scoped symmDiff

variable {I E : Type} {m r k : ℕ} [Fintype I] [DecidableEq I]
  {h : I → ℕ} {D : Finset (Fin r)} {w : Display h E}
  {g : Fin m → I} {x : I → Selection m → E} {Q : Selection m}
  {B : Face.Stair.Table I E Bit r} {A : PairMatrix Bit r m} {s : Selection m}
  {Z : Finset (Fin r)} {hZ : Completed A s Z}


theorem Reachable.active {start tip : I → ℕ}
    (f : Reachable B g x Q h D) (last : Terminal g x Q w)
    (cap : ∀ j : Slots h, start j.1 + j.2.val < 2*k+1)
    (bits : ∀ i, tip i ≤ 1)
    (tight : Complementary (2*k+1) (Layout.stage start (2*k+1)) B)
    (bi : Complementary 1 (Layout.exterior tip) B) (u : I) (pos : 0 < h u) :
    (2*k+1 - (start u + 0) + (if 0 % 2 = tip u then 1 else 0)) % 2 = 1 := by
  let shade := Layout.color tip ∘ address D w
  let depth := levels start (2*k+1) h D
  let enter (i : Slots h) : Frame h D := inl i
  let leave (i : Slots h) : Frame h D := inr (inl i)
  let src (z : ↥D) : Frame h D := inr (inr z)
  have id : Sum.elim enter (Sum.elim leave src) = (fun v => v) := by
    funext v
    rcases v with i|(i|z) <;> rfl
  have m : Complementary 1 shade (selected B D w) :=
    fun i j nz => Layout.full_bipartite bits bi _ _ nz
  have t : Complementary (2*k+1) depth (selected B D w) := grade cap tight
  have sum (a : Slots h) : depth (enter a) + depth (leave a) = 2*k+1+1 := by
    change 2*k+1 - (start a.1 + a.2.val) + (start a.1 + a.2.val + 1) = _
    have := cap a
    omega
  refine t.active_only m (by omega) enter leave src (fun a => by rw [sum a]; omega)
    (fun a => ?_) (fun _ => rfl) ?_ ⟨u,⟨0,pos⟩⟩
  · have := sum a
    rw [show shade (leave a) = shade (enter a) from rfl]
    omega
  rw [id]
  exact (last.compress (B := B) (D := D)).trans_ne f

end GMP.Panels.Shell

