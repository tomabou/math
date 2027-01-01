import FastLDMI.Leap.Execute

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}

variable {D : Store V K} {g : V → K} {X Y : Matrix V V K}
  {r : Report V K} {k : ℤ}

/-- Input at a former branch after its children have been repaired.
    The physical test is expressed in their current coordinates. -/
structure Origin (e : U → V) (C : Finset V) (P Q : Input V K) (D : Store V K)
    (h : V) (g : V → K) (M : Matrix V V K) (x : Store V K) (X : Matrix V V K)
    (f : V → K) : Prop where
  scene : Scene Q C x X
  cover : Span (inside C) e
  amend : Raise P Q (inside C)
  old : Forest P (inside C) D M
  above : Bounds e D.q x.q M X 0 (increase P Q e)
  signal : f ∘ e = Source e g M X
  zero : ∀ i ∉ C, f i = 0
  refines : ∀ i ∈ C, ∀ j ∈ C, x.m i = x.m j → D.m i = D.m j

namespace Origin
variable (a : Origin e C P Q D h g M x X f)
  (b : Branch P (inside C) h q L l g D.toBed M)
include a b

theorem gate : Gate e C P Q D h g M :=
  ⟨a.cover,a.amend,a.old,⟨q,L,l,b⟩⟩

theorem source (i : U) (t : Source e g M X i ≠ 0) : D.q h ≤ x.q (e i) := by
  by_contra k
  apply t
  apply sum_eq_zero
  intro j _
  by_cases w : g (e j) = 0
  · exact mul_eq_zero_of_left w _
  have n : bridge X M e j i = 0 := by
    by_contra v
    exact k ((b.ready.2 _ (a.cover.mem j) w).trans (a.above.above v))
  exact mul_eq_zero_of_right _ n

theorem beam : Beam C x.q (D.q h) f := by
  refine ⟨a.zero,?_⟩
  intro i n
  have j : i ∈ C := by by_contra t; exact n (a.zero _ t)
  obtain ⟨z,rfl⟩ := a.cover.fill i j
  exact source a b z (by rw [← a.signal]; exact n)

theorem start : From e C P Q D h g M x X (D.q h) f 0 := by
  refine ⟨⟨a.scene.trim,le_rfl,by rw [add_zero]; exact a.above,?_⟩,
    (add_zero _).symm,a.signal,?_⟩
  · intro i n
    rw [add_zero]; exact source a b i n
  intro i r u
  have t : x.m i ≠ x.m h := mt (a.refines i r _ b.center) u
  rw [joint,if_neg t]
  have := a.amend.nonneg a.cover
  omega

theorem finish (w : Trace Q C h x X (D.q h) f l r Y) :
    Repaired e (inside C) P Q (crown h q l g D) r.store L Y := by
  have d := start a b
  have z := w.pass
  rw [d.price] at z
  have u := (Pass.climbing d.reached a.cover a.signal b.positive.le z).1
  exact Climbing.finish a.amend a.cover b a.old u (zero_add _)
end Origin


end
end FastLDMI.Leap
