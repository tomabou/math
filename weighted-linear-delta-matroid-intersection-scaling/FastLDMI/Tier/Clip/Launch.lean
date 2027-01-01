import FastLDMI.Tier.Clip.Fold
import FastLDMI.Tier.Rewrite.Start

/-! # Installing the compressed floor and its bucket partition -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Tier
open Polar Arbor Traverse Inventory
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Book V K} {M N : Polar.Change V K} {Y Z : Bin V K}
  {u : Store V K} {D C : V → Prop} {v : Twig V K} {q : V → ℤ}
  {m n a b k : ℕ} {i j h : V} {l : ℤ} {f : V → K}
  {B : Bed V K} {c : V → Twig V K} {d : Disk V K}
  {x y : Traverse.State V K} {t : Policy} {w : Traverse.View V K}
  {r : Axis V} {s : Traverse.Entry V K} {α β : Fin k}
  {F : Stream.Jobs V K k} {z : Route.Locus t F}


open Rewrite
variable [DecidableEq K] {θ mate : V → V} {U : Finset V} {e : V ≃ Fin n}
  {A : Matrix V V K} {w₀ : Reform.Archive K k n}

theorem Proper.cleared (m : ℕ) (g : Traverse.Valid t x a b) (p : Stop t x)
    (c : t.limit = none) : Proper m x := by
  intro i
  cases h : x.nodes (x.m i) with
  | point => exact .point
  | pair => exact .pair
  | fork => exact (p _ _ _ _ _ ⟨g.fixed i,h,fun _ _ d => by rw [c] at d; contradiction⟩).elim

theorem Proper.launch (r : Axis V) (mate : V → V) (v : Reform.Archive K k n)
    (e : V ≃ Fin n) (g : Traverse.Valid t x a b) (p : Choice x U θ) (u : Proper m x) :
    Normal m (bin r x θ (incoming e v)) All (Rewrite.launch r mate x e v U θ) := by
  intro i _
  have d : region All (θ ∘ x.m) (θ (x.m i)) = x.part (x.m i) := by
    ext j
    change (All j ∧ θ (x.m j) = θ (x.m i)) ↔ x.m j = x.m i
    constructor
    · intro q
      have w := congrArg x.m q.2
      rwa [p.within _ (g.fixed _),p.within _ (g.fixed _)] at w
    exact fun w => ⟨trivial,congrArg θ w⟩
  change Clipped m _ (region All (θ ∘ x.m) (θ (x.m i))) (θ (x.m i))
    (leaves mate U x (incoming e v) (held r x θ (incoming e v)) (θ (x.m i)))
  rw [d,leaves,p.within _ (g.fixed i)]
  cases y : x.nodes (x.m i) with
  | point => exact .point
  | pair => exact .pair
  | fork =>
    refine Clipped.hold (G:=layer x θ (incoming e v)) (h:=x.m i) r ?_ y
      (p.within _ (g.fixed i)) (u i)
    exact (mem_frontier ..).mpr ⟨g.fixed i,by rw [y]; trivial⟩

theorem Proper.owners (r : Axis V) (A : Matrix V V K) (g : Traverse.Valid t x a b)
    (p : Choice x U θ) {i j : V} (h : (bin r x θ A).owner i = some j) :
    x.m i = x.m j := by
  let G := layer x θ A
  have q : G.part (x.m i) i := rfl
  by_cases c : x.m i ∈ G.roots
  · have w := (Inventory.active (x:=G) r c).owner q
    rw [Batch.rollup_val] at w
    have y := w.symm.trans h
    cases f : (Batch.gather r G).val (x.m i) with
    | none =>
      rw [Batch.putPackets_none r q f] at y
      contradiction
    | some v =>
      rw [Batch.putPackets_owner r q f] at y
      rw [←Option.some.inj y]
      exact (p.within _ (g.fixed _)).symm
  have w := (Inventory.passive (x:=G) r c).owner q
  obtain ⟨_,_,a⟩ := g.real i
  exact (show x.m j = x.m i from a.inside (i:=i) rfl (w.symm.trans h)).symm

end
end FastLDMI.Tier
