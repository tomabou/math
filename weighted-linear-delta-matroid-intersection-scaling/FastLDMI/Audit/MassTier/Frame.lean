import FastLDMI.Audit.MassTier.Progress

/-! # A refinement of the margin invariant on the actual tasks -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier Tier.Sectional Numeric Scaling Tier.Traverse Pulse
open Tier.Rewrite Tier.Install Numeric.Dynamic Tier.Flux Tier.Service
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 1200

variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  [DecidableEq K]

open Tier.Panel Tier.Tail
variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {A A' : Mat (Axes T I) K} {f g : Snapshot T I K} {x : Memory T I K}
  {R D N L H γ u₀ κ ρ : ℕ} {cfg : Solver T I K} {want : Bool}
  {π : Pricer T I K} {loc : Site T I K} {F : ℤ}

/-- Each extension preserves the initial mass. Only the finishing call can
increase it. The original control locations, state and time fields are unchanged. -/
def tracking (cfg : Solver T I K) (γ N L : ℕ) (loc : Site T I K) (A : Mat (Axes T I) K)
    (α : I → ℤ) (y : Face T I K) (f : Snapshot T I K) (F : ℤ) :
    Margin.Frame I (Progress T I K) (Memory T I K) :=
  { Tail.frame cfg γ N L loc A α y f with
    sound := fun x s =>
      Tail.Good cfg γ N A α y f x s ∧ mass x.now.snap.tree.q = mass f.tree.q
    result := fun x =>
      mass x.snap.tree.q ≤ 2 * mass f.tree.q + 10 * (Fintype.card I : ℤ) * F }

theorem tracks (g : Tail.Ready cfg N u₀ γ) (p : Repairs cfg π γ N κ R loc)
    (price : Prices cfg π γ N R loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y) (b : loc.accepts f.tree)
    (w : Funded cfg γ N f) (l : 0 < L) (h : 8*L ≤ cfg.threshold) (ratio : 1 ≤ R)
    (D : ℕ)
    (fee : ∀ (o C : Finset I) i, |Tier.weight α (({y with origin := o}).watch C).marks i| ≤ F) :
    Margin.Spec (tasks cfg π α) (tracking cfg γ N L loc A α y f F) (display y f)
      cfg.threshold R D L (3*κ) := by
  have paid : 4*Tail.unit cfg γ N ≤ 3*κ := by have := p.enough; omega
  refine ⟨?_,?_,?_⟩
  · obtain ⟨c,k,t⟩ := started g a v w h paid
    let q := startAt cfg α (display y f,8*L)
    exact ⟨q.val.1,q.val.2,q.time,⟨rfl,rfl⟩,⟨⟨c,start_at g a v w h⟩,k⟩,t⟩
  · intro x s i old le ceil
    have d : s ≤ R*s := Nat.le_mul_of_pos_left _ ratio
    obtain ⟨c,k,t⟩ := expanded g a v (x₀:=x) old.1.1 d ceil
    have eq := (step_at g a v (x₀:=x) old.1.1 ceil).trans old.1.2
    let q := stepAt cfg α (x,R*s)
    refine ⟨q.val.1,q.val.2,q.time,⟨rfl,rfl⟩,⟨⟨c.state,eq⟩,k⟩,c.stable,?_⟩
    exact t.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ paid) _)
  · intro x z s i j cost old le ceil go hz cheap
    have d : s ≤ R*s := Nat.le_mul_of_pos_left _ ratio
    have r := (expanded g a v (x₀:=x) old.1.1 d ceil).1
    have eq : (stepAt cfg α (x,R*s)).val.1 = z := congrArg Prod.fst go.1
    rw [eq] at r
    obtain ⟨_,k,j,t⟩ := r.complete g p a v b l le ceil i
    have o := (finish_at price a v b r ceil i fee).trans_eq
      (congrArg (fun m : ℤ => 2 * m + 10 * (Fintype.card I : ℤ) * F) hz.1.2)
    let q := finishAt cfg π α (z,s,i)
    exact ⟨q.val,q.time,⟨rfl,rfl⟩,o,k,j,t⟩

end
end FastLDMI.Audit.Mass
