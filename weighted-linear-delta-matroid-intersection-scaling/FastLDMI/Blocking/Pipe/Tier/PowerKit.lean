import FastLDMI.Blocking.Pipe.Tier.Nested

/-! A single rectangular seed suffices for all additional epoch products. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Epoch
namespace Schedule
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {π : Plan} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

structure Supply (z : Kit) (E : MM.Seed) (C L : ℕ) : Prop where
  valid : z.Valid C L
  multiply : ∃ t, Curve.Verified E (12*z.depth) (3*z.depth) (6*z.depth) (18*z.depth) t ∧
    t+2000 ≤ C

theorem enlarge (h : z.Valid C L) (v : C ≤ m) : z.Valid m L := by
  obtain ⟨s,t,u,w,f,i,j,l⟩ := h.rates.core.bounds
  have g : (C:ℝ) ≤ m := by exact_mod_cast v
  exact ⟨⟨⟨z.pos,h.rates.core.price.trans_le v,s,t,u,w,f,i.trans g,j.trans g,l.trans g⟩,
    Format.menu_up h.rates.tiles v⟩,h.finish⟩

theorem obtain_supply (u : 0 < r) :
    ∃ z E C L, z.depth = r ∧ Supply z E C L := by
  obtain ⟨z,C,L,h,a⟩ := Format.valid_exists u
  have b : Rectangle.U ((12*z.depth:ℕ):ℝ) ((3*z.depth:ℕ):ℝ) ((6*z.depth:ℕ):ℝ)
      ≤ ((18*z.depth:ℕ):ℝ) := by
    have e : (0:ℝ) < z.depth := by exact_mod_cast z.pos
    push_cast
    rw [show 12*(z.depth:ℝ) = 2*(6*(z.depth:ℝ)) by ring,Curve.rightWing (by linarith)
      (by linarith)]
    linarith
  obtain ⟨E,t,v⟩ := Curve.verify b
  exact ⟨z,E,C+(t+2000),L,h,enlarge a (Nat.le_add_right ..),t,v,Nat.le_add_left ..⟩

end Schedule
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
