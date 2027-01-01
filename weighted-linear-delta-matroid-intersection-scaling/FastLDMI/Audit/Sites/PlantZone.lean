import FastLDMI.Audit.Sites.WeaveZone

/-!
Locality for an entire recursively installed forest. The induction
passes the child frame, including the order witness, directly from
the physical splitter. The assertion for an engine is about its whole
`Measured` result, not just about the represented linear form.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable [DecidableEq K] [Fintype V] {A : Label V K} {D : Finset V}
    {u : V → V} {o : Extended.Reply V K} {P : List (Label V K)}
    {N : List (Bundle V K)}

theorem PlantRows.locality (c : Fintype.card V ≤ 2^k) (q : PlantRows h B k D u A o m) :
    Ready d A.rows → Input h B A.site D u →
    (o.pivot ∈ A.site.zone ∧ Reads A.site.zone o.api) ∧
      ∀ g, AgreeRows A.rows A.normal g → PlantRows h B k D u (A.withRow g) o m := by
  refine PlantRows.rec
    (motive_1 := fun A o m _ => Ready d A.rows → Input h B A.site D u →
      (o.pivot ∈ A.site.zone ∧ Reads A.site.zone o.api) ∧
        ∀ g, AgreeRows A.rows A.normal g → PlantRows h B k D u (A.withRow g) o m)
    (motive_2 := fun P N m _ => ∀ s, (∀ X ∈ P, Ready d X.rows ∧ Input h B X.site D u ∧
      X.site.zone ⊆ s) → ReadsEach s (Loom.flat (blocks N))) ?_ ?_ ?_ ?_ q
  · intro A e _ p
    have a : A.pivot ∈ A.rows := List.mem_toFinset.mp p.active.mem
    refine ⟨base_here a D u,fun g y => ?_⟩
    rw [local_base a y]
    exact .base e
  · intro A P N o x y t e w v g ih a p
    have z := ih A.site.zone (w.frame c a p)
    obtain ⟨r,u⟩ := g.locality (List.mem_toFinset.mp p.active.mem) z
    exact ⟨r,fun _ l => .branch e w v (u _ l)⟩
  · intro s _
    simp [ReadsEach,Loom.flat,blocks]
  intro A o P N x y _ _ i j s p
  obtain ⟨⟨a,b,t⟩,w⟩ := List.forall_mem_cons.mp p
  obtain ⟨q,z⟩ := (i a b).1
  exact ReadsEach.cons.mpr ⟨⟨t q,z.mono t⟩,j _ w⟩

theorem ForestRows.locality (c : Fintype.card V ≤ 2^k)
    (q : ForestRows h B k D u P N m) (p : ∀ X ∈ P, Ready d X.rows ∧ Input h B X.site D u ∧
      X.site.zone ⊆ s) : ReadsEach s (Loom.flat (blocks N)) := by
  induction P generalizing m N with
  | nil => cases q; simp [ReadsEach,Loom.flat,blocks]
  | cons X P ih =>
    cases q with
    | cons e y =>
      obtain ⟨⟨a,b,t⟩,w⟩ := List.forall_mem_cons.mp p
      obtain ⟨i,j⟩ := (e.locality c a b).1
      exact ReadsEach.cons.mpr ⟨⟨t i,j.mono t⟩,ih y w⟩

end FastLDMI.Audit.Sites
