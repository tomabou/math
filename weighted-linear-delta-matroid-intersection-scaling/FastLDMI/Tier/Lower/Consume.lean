import FastLDMI.Tier.Lower.Release

/-! # One search at a low stage -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Lower
open Polar Arbor Numeric Scaling Traverse Pulse Install Numeric.Dynamic Service Panel Tail
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {A A' : Mat (Axes T I) K} {f g : Snapshot T I K} {u : Store (Axes T I) K}
  {x x' : Memory T I K} {z : Zone}
  {m n M R D N L γ u₀ κ ρ a b : ℕ}
  {cfg : Solver T I K} {π : Pricer T I K} {loc : Site T I K}


variable [DecidableEq K]
variable (p : Spec cfg π N u₀ γ κ R D ρ loc)

def consume (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (mark : Bool) (x : Memory T I K) :=
  test mark (fun _ => Tail.consume cfg π α x)
    (fun _ => (DTree.Admission.clean cfg).single α x)

include p

theorem extra {v j : ℕ} (s : 0 < v) (w : j ≤ 6*(3*κ)) :
    2+j*v ≤ fee N κ R D ρ*v := by
  have g := p.repair.enough
  have e := p.core.rate
  have a : 2+j ≤ fee N κ R D ρ := by unfold fee; omega
  have b := Nat.mul_le_mul_right v a
  rw [Nat.add_mul] at b
  omega

theorem consume_spec (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (h : Active cfg N γ R ρ z f) (b : loc.accepts f.tree) :
    let q := consume cfg π α z.marked (display y f)
    (∃ y', Mounted A α y' q.val ∧ y.Consume z.marked y') ∧
    Active cfg N γ R ρ z q.val.snap ∧ loc.accepts q.val.snap.tree ∧
      q.time+credit cfg N γ κ z q.val ≤ credit cfg N γ κ z (display y f) +
        fee N κ R D ρ * (seek cfg.threshold u₀ z + changed y.marks q.val.marks) := by
  have g := p.core.dimension.high
  dsimp only
  cases e : z.marked with
  | true =>
    obtain ⟨q,c⟩ := Tail.marked p.core p.repair a v b (h.funded e)
    refine ⟨q.state,⟨h.low,h.room,fun _ => q.funded,by simp [e]⟩,q.place,?_⟩
    simp only [consume,test_val,test_time,if_true,credit,e,seek]
    have t := extra p (v:=cfg.threshold+changed y.marks
      (Tail.consume cfg π α (display y f)).val.marks) (by omega) le_rfl
    omega
  | false =>
    obtain ⟨q,c⟩ := p.core.unmarked a v (h.clean e)
    refine ⟨q.numerical,⟨h.low,h.room,by simp [e],fun _ => q.empty⟩,
      loc.keep q.location b,?_⟩
    simp only [consume,test_val,test_time,credit,e,seek,Bool.false_eq_true,if_false,
      Nat.zero_add,Nat.add_zero]
    have r : 0 < cfg.threshold*(1+u₀) := Nat.mul_pos (by omega) (by omega)
    have d := extra p r (show 257*Tail.unit cfg γ N ≤ 6*(3*κ) by have := floor p; omega)
    exact ((Nat.add_le_add_left c 2).trans d).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

end
end FastLDMI.Tier.Lower
