import FastLDMI.Tier.Expose.Layer

/-! # All roots carrying a changed price are small at the end of the walk -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


theorem small (w : Traverse.Valid (policy s) x a b) (d : Stop (policy s) x)
    (c : Cache P x.bank All (blank x) L)
    (e : 3 ≤ m) (r : Flux.Readable (Service.toDepth m s) x i) :
    (Tiny.area x.m (x.m i)).card < m := by
  have u := c.stored i trivial
  rw [← Tiny.partOf_all] at u
  change Stored P x.bank (Tiny.partOf x.m (x.m i)) (x.m i) x.q L (x.nodes (x.m i)) at u
  by_contra! b₀
  refine b₀.not_gt (Tiny.short_root u e (i:=i) ?_)
  have h : Tiny.partOf x.m (x.m i) = Rewrite.cell x i := Tiny.part_at (blank x) x.bank _
  change Flux.Path _ _ (Tiny.partOf x.m _) _ _
  rw [h]
  have k := r.2
  cases t : x.nodes (x.m i) with
  | point | pair => trivial
  | fork l f B c =>
    rw [t,Flux.Path] at k
    rw [Flux.Path]
    have b : m ≤ Inventory.size (x.part (x.m i)) := by
      rw [← show Tiny.partOf x.m (x.m i) = x.part (x.m i) from h,
        Track.measure (c:=Tiny.partOf x.m (x.m i)) (C:=Tiny.area x.m (x.m i)) (fun _ => Iff.rfl)]
      exact b₀
    exfalso
    refine d _ _ _ _ _ ⟨w.fixed i,t,?_⟩
    intro _
    rw [w.equal (x.m i) i (w.fixed i)]
    exact k.1 b

namespace Layer
variable (p : Layer m s δ P Y D J x L)
include p

theorem roots (w : Traverse.Valid (policy s) x a b) (d : Stop (policy s) x) (e : 3 ≤ m)
    (z : Inventory.Account m Y All n R) (r : Tiny.Raise P Q D J) (u : Q = Tiny.payment P Q.pay) :
    Tiny.Roots m (δ-s) P Q Y (blank x) L D J := by
  refine Tiny.roots_of_bound p.cache z p.normal (p.clear w) r u p.tags ?_
  rintro h ⟨i,t⟩
  obtain ⟨j,b⟩ := mem_inter.mp t
  have g : x.m i = h := Tiny.mem_area.mp b
  subst h
  rcases p.reach _ j with y | y
  · exact small w d p.start e y
  have f := small w d p.start e y
  rw [show x.m (P.mate i) = x.m i from p.start.same trivial] at f
  exact f

end Layer
end
end FastLDMI.Tier.Expose
