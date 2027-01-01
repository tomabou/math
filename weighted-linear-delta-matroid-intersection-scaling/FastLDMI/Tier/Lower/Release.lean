import FastLDMI.Tier.Lower.Reset

/-! # Releasing all pending records, restoring ordinary rows -/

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

structure Released (loc : Site T I K) (A : Mat (Axes T I) K) (α : I → ℤ)
    (y : Face T I K) (f : Snapshot T I K) (x : Memory T I K) : Prop where
  state : ∃ y', Mounted A α y' x ∧ y.Open false y'
  clean : Clean x.snap
  location : Location f.tree x.snap.tree
  placed : loc.accepts x.snap.tree
  clipped : ∀ m, Normal m x.snap.bank All x.snap.tree

theorem Released.ordinary (q : Released loc A α y f x)
    (v : Numeric.Valid A' α B y) (d : Mounted A α y' x) (o : y.Open false y') :
    Ordinary y' x.snap.tree ∧ y'.origin = x.snap.saved.saved ∧
      ∀ m, Normal m .empty All x.snap.tree :=
  ⟨d.2.finish q.clean (v.open_cache o).1,d.2.origin q.clean,
    fun m => exposed (q.clipped m) q.clean⟩

include p

theorem release (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (h : Active cfg N γ R ρ z f) (b : loc.accepts f.tree) :
    (cfg.full α false (display y f)).Ensures (Released loc A α y f)
      (credit cfg N γ κ z (display y f)+fee N κ R D ρ*N) := by
  have q := p.core.release a v h.ledger
  obtain ⟨⟨d,_⟩,c⟩ := q cfg.threshold
  obtain ⟨y',m,k,_⟩ := d.numerical
  exact ⟨⟨⟨y',m,k rfl⟩,d.empty,d.location,loc.keep d.location b,fun i => (q i).1.2⟩,
    c.trans (Nat.add_le_add (h.payment y κ) (Nat.mul_le_mul_right N (last p)))⟩

theorem release_ordinary (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (h : Active cfg N γ R ρ z f) (b : loc.accepts f.tree) :
    let q := cfg.full α false (display y f)
    ∃ y', Mounted A α y' q.val ∧ y.Open false y' ∧ Ordinary y' q.val.snap.tree ∧
      (∀ m, Normal m .empty All q.val.snap.tree) ∧ q.val.snap.saved.saved = y'.origin ∧
      Location f.tree q.val.snap.tree ∧ loc.accepts q.val.snap.tree ∧ Clean q.val.snap ∧
      q.time ≤ credit cfg N γ κ z (display y f)+fee N κ R D ρ*N := by
  obtain ⟨d,c⟩ := release p a v h b
  obtain ⟨y',m,o⟩ := d.state
  obtain ⟨s,e,n⟩ := d.ordinary v m o
  exact ⟨_,m,o,s,n,e.symm,d.location,d.placed,d.clean,c⟩

end
end FastLDMI.Tier.Lower
