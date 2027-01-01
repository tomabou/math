import FastLDMI.Crossing.Separation

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


variable (w : Unroll.Path P U s)
include w in
theorem ordinary (a : Fin k) : ∀ i ∈ (s a).scope, P.mate i ≠ i := by
  have stepOrd {x y : Stripe V K} {L M} {e : Event V K} (t : Step P U x L e y M) :
      ∀ i ∈ e.scope, P.mate i ≠ i := by
    cases t with
    | branch o =>
      intro i u
      exact o.branch.ordinary i (by simpa [emit,covers] using u)
  exact stepOrd (w.step a)

include w in
theorem scope_stable (a : Fin k) : Stable P.mate (s a).scope := by
  intro i
  apply (w.step a).closed
  exact w.later (((Ground.small (w.valid 0) w.bottom).part i _).mpr (.inr rfl)).symm
    (Nat.zero_le _) a.isLt.le

include w in
theorem paired (r : Stable P.mate Z) (a : Fin k) : Paired P.mate (Z ∩ (s a).scope) := by
  refine ⟨fun i h => ?_,fun i _ => (Ground.small (w.valid 0) w.bottom).back i,
    fun i h => ordinary w a _ (mem_inter.mp h).2⟩
  simpa only [mem_inter,← r i,← scope_stable w a i] using h

def Mark (s : Fin k → Event V K) (Z : Finset V) (a : Fin k) :=
  (Z ∩ (s a).scope).Nonempty

structure Pass (w : Unroll.Path P U s) (Z : Finset V)
    (m : Node k V → Node k V) : Prop extends Match (Edge (slab w)) (chosen Z) m where
  cross : ∀ a, Mark s Z a → Crosses (chosen Z) (side s a) m

open scoped Classical

theorem exists_pass {f : V → ℤ} {r : ℤ} (p : Alt P.mat) (t : Separates P Z f r) :
    ∃ m, Pass w Z m := by
  let A := univ.filter (Mark s Z)
  have h : Reg (slab w) (chosen Z) := (reg w p _).mpr ((reg_stable w p t.stable).mpr t.reg)
  suffices u : ∀ q ⊆ A.image (side s), q.Nonempty → ¬ Reg (Pf.masked (slab w) q) (chosen Z) by
    obtain ⟨m,z,g⟩ := hittings (alt_slab w p) h _ u
    exact ⟨m,z,fun a v => g _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,v⟩))⟩
  intro q d z
  let B := A.filter fun a => side s a ∈ q
  have eq : q = B.image (side s) := by
    ext c; constructor
    · intro r
      obtain ⟨a,b,rfl⟩ := mem_image.mp (d r)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨b,r⟩)
    intro r; obtain ⟨a,b,rfl⟩ := mem_image.mp r
    exact (mem_filter.mp b).2
  rw [eq,masked_reg w p]
  apply uncuttable w p t
  · intro c r; obtain ⟨a,_,rfl⟩ := mem_image.mp r
    exact scope_stable w a
  · intro c r; obtain ⟨a,_,rfl⟩ := mem_image.mp r
    exact ordinary w a
  rw [eq] at z
  obtain ⟨a,b⟩ := image_nonempty.mp z
  exact ⟨_,mem_image_of_mem _ b,(mem_filter.mp (mem_filter.mp b).1).2⟩


end
end FastLDMI.Crossing
