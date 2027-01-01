import FastLDMI.Crag.Ledger

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Crag
open Global.Finder Arms Polar Gale Shoal Reef
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j k p : U} {x y : U → K} {z : V} {g : V → K} {q : U → ℤ} {S : Slots U}
    {s t d : Finset V} {A X Y : Site V K} {N β b n : ℕ}

variable {C : Context U V K} {L : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K}


/-- A local list in the priority order used for lookup. All linear forms are
on the unexpanded input, while supports are on the expanded axes. -/
structure Correct (C : Context U V K) (A : Site V K) (L : Ledger U V K) : Prop where
  useful : Useful (fun _ => True) act L.entries
  within : ∀ e ∈ L.entries, ∀ j, e.vec j ≠ 0 → C.embed j ∈ A.zone
  hue : ∀ e ∈ L.entries, ∃ t, Fen.colored C.price t e.vec ∧
    ∀ i, e.name = some i → C.price i = t
  silent : ∀ x, Hush (act x) L.entries →
    ¬sees C.hub C.form A.zone A.normal (C.lift x)
  best : ∀ x e, First (act x) e L.entries →
    Best C.star C.arms C.hub C.form A (C.lift x) e.pick
  named : ∀ i, occurs L.entries i → C.embed i ∈ C.arms ∧ i ≠ C.blank ∧
    i ≠ C.pivot ∧ C.embed i ∈ A.zone
  order : ∀ P e R, L.entries = P ++ e :: R → ∀ i, e.name = some i →
    ∀ j, occurs R j → C.slots.height j < C.slots.height i
  pass : ∀ P e R, L.entries = P ++ e :: R → ∀ i, e.name = some i →
    ∀ x, Hush (act x) P → ∀ y ∈ C.arms,
    C.slots.height i < C.slots.height (C.project y) ∨ (y = C.embed i ∧ act x e = 0) →
    ∀ d, y ∈ d → ¬Won C.hub C.form A (C.lift x) d
  ordinary : ∀ e ∈ L.entries, ∀ i, e.name = some i →
    ∀ x, act x e = x i + Jet.value L.rods (L.cash x) i
  hides : ∀ i, occurs L.entries i → ∀ e ∈ special L.entries, e.vec i = 0
  free : ∀ i, occurs L.entries i → ∀ j, L.roots j i = 0
  line : ∀ u J, Barrier L.entries u J → Jet.Line C.slots C.price u J L.rods
  idle : Disjoint A.zone C.star → L.rods = [] ∧ L.roots = 0

theorem no_line (u : Record U K) (J : List U) : Jet.Line S q u J [] :=
  ⟨by simp, .nil⟩


end
end FastLDMI.Crag
