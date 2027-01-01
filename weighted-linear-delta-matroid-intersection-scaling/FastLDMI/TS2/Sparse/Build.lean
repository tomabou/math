import FastLDMI.TS2.Sparse.Tail

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Sparse

open Compress Projection Refill
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)} {d : Axis V}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}

variable {mix : Fin n → Fin l → K} {Z : Patch V K m}
    {W : Matrix V (Fin m) K}

def graft (J : Finset V) (π : V → Fin m) (Y : Record (Fin m) K) (D : Finset (Fin m))
    (W : Matrix V (Fin m) K) (v : V → ℕ) : Patch V K m where
  active := J
  add := Matrix.of fun i => if i ∈ J then Y.vector (π i) else W i
  part i := if i ∈ J then Y.pick (π i) else D
  priority := v

variable {z : V → ℕ}

theorem old (u : i ∈ J) (e : Fin m → V) (x : V) :
    (Patch.result e (graft J π Y D W z) x).pick i = (raised e π Y).pick i ∧
    (Patch.result e (graft J π Y D W z) x).vector i = (raised e π Y).vector i := by
  change (if i ∈ J then ((if i ∈ J then Y.pick (π i) else D).image e) else _) = _ ∧
    (if i ∈ J then lift e (if i ∈ J then Y.vector (π i) else W i) else _) = _
  simp only [if_pos u]
  exact ⟨rfl,rfl⟩

theorem updated (u : i ∉ J) (e : Fin m → V) (x : V) :
    (Patch.result e (graft J π Y D W z) x).pick i = insert i (D.image e) ∧
    (Patch.result e (graft J π Y D W z) x).vector i = Star.unitVec K i + lift e (W i) := by
  change (if i ∈ J then _ else insert i ((if i ∈ J then Y.pick (π i) else D).image e)) = _ ∧
    (if i ∈ J then _ else Star.unitVec K i + lift e (if i ∈ J then Y.vector (π i) else W i)) = _
  simp only [if_neg u,and_self]

theorem expanded (b : Reduced s h R w B f β e π t k Y)
    (u : Refill.Tail s h R w B f e π D X) (a : Map R β α ρ mix) :
    Expanded s h R w B f β (e k) (raised e π Y)
      (Patch.result e (graft (Core s h R) π Y D (effect α ρ π mix X) z) (e k)) := by
  refine ⟨rfl,?_,?_⟩
  · intro i m
    rw [b.best.indices] at m
    exact old (mem_erase.mp m).2 _ _
  intro i n
  refine ⟨D.image e,Refill.lifted e π X,u.top i n,u.signal i n,(updated n _ _).1,?_⟩
  rw [(updated n _ _).2,a.linear];rfl

theorem correct (b : Reduced s h R w B f β e π t k Y)
    (u : Refill.Tail s h R w B f e π D X) (a : Map R β α ρ mix) (z : V → ℕ) :
    Patch.Valid s h (e k) w B f e
      (graft (Core s h R) π Y D (effect α ρ π mix X) z) := by
  refine ⟨b.scope.image,b.scope.inj,subset_union_left,b.best.root,?_,?_,
    (expanded b u a).solve b.toSkeleton b.best⟩
  · intro i n j r
    change i ∉ Core s h R at n
    change (if i ∈ Core s h R then Y.vector (π i) else effect α ρ π mix X i) j ≠ 0 at r
    rw [if_neg n] at r
    exact a.only b.toValid n u b.scope.inj r
  intro i n j r
  change i ∉ Core s h R at n
  change j ∈ if i ∈ Core s h R then Y.pick (π i) else D at r
  rw [if_neg n] at r
  exact (u.top i n).1.2 _ (mem_image_of_mem _ r)

end Sparse

end
end FastLDMI.TS2
