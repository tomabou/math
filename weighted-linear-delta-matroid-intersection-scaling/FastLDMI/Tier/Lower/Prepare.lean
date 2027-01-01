import FastLDMI.Tier.Lower.Consume

/-! # Covered caps and measured margin search -/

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

include p

theorem prepare_spec (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (h : Active cfg N γ R ρ z f) (b : loc.accepts f.tree)
    (l : z.cap = some L) (d : 0 < L) :
    ∃ x c, Tail.prepare cfg π α R D (display y f,L) x c ∧
      (∃ y', Mounted A α y' x ∧ y.Open true y') ∧
      Active cfg N γ R ρ z x.snap ∧ Prepared z x.snap ∧ loc.accepts x.snap.tree ∧
      c+credit cfg N γ κ z x ≤ credit cfg N γ κ z (display y f) +
        fee N κ R D ρ*(cfg.threshold*Dispatch.root L+changed y.marks x.marks) := by
  have e : z.marked = true := by simp [Zone.marked,l]
  obtain ⟨x,c,q,u,w⟩ := Tail.prepared p.core p.repair a v b (h.funded e)
    d p.margin (h.room _ l)
  refine ⟨x,c,q,u.state,⟨h.low,h.room,fun _ => u.funded,by simp [e]⟩,
    ?_,u.location,?_⟩
  · intro m k
    cases Option.some.inj (k.symm.trans l)
    exact u.clear
  simp only [credit,e,if_true]
  exact w.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left _ (32*κ))) _)

omit p in
theorem prepare_det (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ) (R D L : ℕ) :
    Scaling.Task.Deterministic (fun (x : Memory T I K) => Tail.prepare cfg π α R D (x,L)) :=
  fun a b => Tail.unique cfg π α R D a b

end
end FastLDMI.Tier.Lower
