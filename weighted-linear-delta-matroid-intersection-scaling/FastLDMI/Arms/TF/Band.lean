import FastLDMI.Arms.Dag.Archive

/-! # A block of terminal positions at a component

Each block has a position for the distinguished axis and a chain of
transit positions in order of increasing priority. The latter carry the
recursive answers and their real selections.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

structure Band (I V K : Type) where
  site : Site V K
  via : Finset I
  cap : I

variable {I V K : Type} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {f g x y r : V → K} {A : Site V K}
    {s t u q : Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {D E : List (Slot V K)} {v : I → V → K} {d : I → Finset V}
    {a b w : Finset I} {i j : I} {C : Board I K}

def Band.full (X : Band I V K) := insert X.cap X.via

def Before (X Y : Band I V K) :=
  ∀ i ∈ X.full, ∀ j ∈ Y.full, i < j

def Aligned (P : List (Band I V K)) := P.Pairwise Before

def Available (a : Finset I) (P : List (Band I V K)) :=
  ∀ i ∈ a, ∃ X ∈ P, i ∈ X.via

structure Inlet (h : V → V) (B : Matrix V V K)
    (v : I → V → K) (d : I → Finset V) (X : Band I V K) : Prop where
  sep : X.cap ∉ X.via
  dim : X.via.card + 1 = X.site.zone.card
  base : v X.cap = X.site.base
  inside : ∀ i ∈ X.via, X.site.inside (v i)
  real : ∀ i ∈ X.via, Packet h X.site.zone (d i)
  covers : ∀ t, Packet h X.site.zone t → ∀ r,
    r ⬝ᵥ echo B t X.site.normal ≠ 0 → ∃ i ∈ X.via, r ⬝ᵥ v i ≠ 0
  up : ∀ i ∈ X.via, ∀ t, Packet h X.site.zone t → d i ⊆ t → ∀ r,
    r ⬝ᵥ echo B t X.site.normal ≠ 0 →
    ∃ j ∈ X.via, i ≤ j ∧ r ⬝ᵥ v j ≠ 0 ∧ (i = j → d i = t)
  down : ∀ i ∈ X.via, ∀ r, r ⬝ᵥ v i ≠ 0 →
    ∃ j ∈ X.via, i ≤ j ∧ r ⬝ᵥ echo B (d j) X.site.normal ≠ 0

def Ready (h : V → V) (B : Matrix V V K)
    (v : I → V → K) (d : I → Finset V) (P : List (Band I V K)) :=
  ∀ X ∈ P, Inlet h B v d X

section
omit [Fintype I] [Fintype V] [DecidableEq V] [Field K]

theorem Band.head (X : Band I V K) : X.cap ∈ X.full := mem_insert_self _ _

theorem Band.mem (m : i ∈ X.via) : i ∈ X.full := mem_insert_of_mem m

theorem Before.via (p : Before X Y) (m : i ∈ X.via) (n : j ∈ Y.via) : i < j :=
  p i (Band.mem m) j (Band.mem n)

theorem Aligned.cons (p : Aligned (X :: P)) : (∀ Y ∈ P, Before X Y) ∧ Aligned P :=
  List.pairwise_cons.mp p

theorem Aligned.split (p : Aligned (P ++ R)) :
    Aligned P ∧ Aligned R ∧ ∀ X ∈ P, ∀ Y ∈ R, Before X Y :=
  List.pairwise_append.mp p

theorem Available.early (g : Aligned (P ++ [X])) (m : Available a P)
    (e : i ∈ X.via) : Top a i := by
  intro j n
  obtain ⟨Y,k,l⟩ := m _ n
  exact (g.split.2.2 _ k _ (.head _)).via l e

theorem Available.out (g : Aligned (X :: P)) (m : Available a P)
    (e : i ∈ X.via) : i ∉ a := by
  intro z
  obtain ⟨Y,k,l⟩ := m _ z
  exact lt_irrefl _ ((g.cons.1 _ k).via e l)

end

omit [Fintype I] in
theorem Inlet.reached (p : Inlet h B v d X) (k : Clean h B X.site.zone)
    (a : X.site.Active h B) (o : ¬X.site.off r) : ∃ i ∈ X.via, r ⬝ᵥ v i ≠ 0 := by
  obtain ⟨t,q,z⟩ := (a.power _ o).response k
  exact p.covers _ q _ z

end FastLDMI.Arms.TF
