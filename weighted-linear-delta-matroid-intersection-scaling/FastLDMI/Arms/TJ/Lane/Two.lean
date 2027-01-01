import FastLDMI.Arms.TJ.Lane.Pair

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Lane

variable {A I K : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I] [Field K]
    {a b : A} {i j k : I} {J : A → Board I K} {R : I → I → K}
    {ρ : I → K} {t w : Finset I}

variable {x y z : Idx A I} {S U : Finset (Idx A I)}
    {u : Col (Idx A I) K} {v : Col I K}

theorem agree (w : Fit J R) :
    Two (columns J R ρ) (bundle a t)
      (columns J R ρ (pos i)) (columns J R ρ (pos j)) ↔
    Two (view (symbols (J a)) ρ) t
      (view (symbols (J a)) ρ i) (view (symbols (J a)) ρ j) := by
  constructor
  · intro n v m e y
    have b : Through (columns J R ρ) (bundle a t) (lift a v) := by
      refine ⟨lift_on a m.1,?_⟩
      intro x
      induction x using Lane.cases with
      | u b => intro;rw [src_eval];rfl
      | v k =>
        intro h
        rw [lift_eval w]
        exact m.2 k (pos_bundle.mp h)
    exact lift_zero (n _ b ((lift_eval w).trans e) ((lift_eval w).trans y))
  intro n u m e y
  have b : Through (view (symbols (J a)) ρ) t (compact a u) :=
    ⟨compact_on m.1,fun k l => (compact_eval w m.1).symm.trans (m.2 _ (pos_bundle.mpr l))⟩
  have g := m.2 _ (src_bundle.mpr rfl)
  rw [src_eval] at g
  exact compact_zero m.1 g (n _ b ((compact_eval w m.1).symm.trans e)
    ((compact_eval w m.1).symm.trans y))

def tags (A : Type) (T : List (I × I)) : List (Idx A I × Idx A I) :=
  T.map fun x => (pos x.1,pos x.2)

theorem tag {T : List (I × I)} (p : (i,j) ∈ T) : (pos i,pos j) ∈ tags A T :=
  List.mem_map.mpr ⟨_,p,rfl⟩

theorem source_rank (w : Fit J R) (o : Dag.Ordered (columns J R ρ))
    (g : Opt (columns J R ρ) univ (columns J R ρ (pos i)) (columns J R ρ (pos j)) S) :
    ∃ a, S = bundle a (pull S) ∧
      Two (view (symbols (J a)) ρ) (pull S) (view (symbols (J a)) ρ i) (view (symbols (J a)) ρ j) ∧
      (∀ b t, Two (view (symbols (J b)) ρ) t (view (symbols (J b)) ρ i)
        (view (symbols (J b)) ρ j) → Beats (pull S) t) ∧
      (∀ b, Two (view (symbols (J b)) ρ) (pull S) (view (symbols (J b)) ρ i)
        (view (symbols (J b)) ρ j) → b ≤ a) := by
  obtain ⟨a,p⟩ := format o g.two
  have b := g.two
  rw [p] at b
  have t := g.best
  rw [p] at t
  exact ⟨a,p,(agree w).mp b,
    fun b v e => beats (t _ (subset_univ _) ((agree w).mpr e)),
    fun b e => priority (t _ (subset_univ _) ((agree w).mpr e))⟩

end Lane

end
end FastLDMI.Arms.TJ
