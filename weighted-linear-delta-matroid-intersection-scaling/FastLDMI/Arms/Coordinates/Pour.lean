import FastLDMI.Arms.Coordinates.Ordered

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # Charged survey followed by a topological pour -/

variable {M : Fin n → Site V K} {L Z : Finset (Fin n)} {i j k : Fin n}
    {G : Fin n → Fin n → Bool} {a : Fin n → ℕ} {P : List (Site V K)}


structure Visible (h : V → V) (B : Matrix V V K) (s : Finset V)
    (f : V → K) (P : List (Site V K)) (u : Finset V) : Prop where
  chart : ∃ (I : Type) (A : I → Site V K) (D : Finset I),
    Survey h B s f A D ∧ Poured h B s A D P u

theorem Visible.flow (c : Visible h B s f P u) :
    Route.Flow h B f s P u := by
  obtain ⟨_,_,_,w,z⟩ := c.chart
  refine ⟨w.clean,z.march,?_,fun i y => w.off _ (z.march.sub y) (z.rest i y)⟩
  intro X y
  obtain ⟨i,v,rfl⟩ := (z.cover X).mp y
  exact w.source _ v

variable [DecidableEq K]

abbrev arcs (B : Matrix V V K) (R : Report V K n) := graph B R.labels R.live
abbrev incomingCount (B : Matrix V V K) (R : Report V K n) := initial (arcs B R).result R.live

inductive Pour (d : Axis V) (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K) :
    List (Site V K) → Finset V → ℕ → Prop
  | order {R j P k} : Inspect d h B s f R j →
      Queue R.labels (arcs B R).result R.live (incomingCount B R).result P k →
      Pour d h B s f P R.rest
        (j+(arcs B R).time+(incomingCount B R).time+k+
          steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.jump,.read,
            .jump,.read,.write,.write])

theorem poured (d : Axis V) (f : V → K) (c : Clean h B s) :
    ∃ P u m, Pour d h B s f P u m := by
  obtain ⟨R,j,q⟩ := inspected d f c
  obtain ⟨_,_,z⟩ :=
    queued R.labels (arcs B R).result R.live (incomingCount B R).result
  exact ⟨_,_,_,.order q z⟩

theorem price {i j k l m n : ℕ} (e : m = n) (f : l ≤ m)
    (c : i ≤ 43000*(n+1)^2) (d : j ≤ 60*(m+1)^2)
    (g : k ≤ 30*(m+1)^2) {t : ℕ} (q : t ≤ 40*(m+1)*(l+1)) :
    i+j+k+t+15 ≤ 44000*(n+1)^2 := by
  subst m
  nlinarith

theorem Pour.correct (p : Pour d h B s f P u m) (c : Clean h B s) :
    Visible h B s f P u ∧ m ≤ 44000*(s.card+1)^2 := by
  cases p with
  | @order R j Q k t z =>
    obtain ⟨w,l⟩ := t.correct c
    have r := z.correct w.survey (graph_match _ _ _) (initial_eq _ _)
      Subset.rfl Subset.rfl w.survey.sub (fun _ y _ => y) w.left
    refine ⟨⟨_,_,_,w.survey,r⟩,?_⟩
    have g := graph_time w.survey.toNetwork (length_order d s).symm.le
    have b := card_le_univ R.live
    rw [Fintype.card_fin] at b
    exact price (length_order d s) b l g (initial_time _ _) z.bound

end FastLDMI.Arms.Coordinates
