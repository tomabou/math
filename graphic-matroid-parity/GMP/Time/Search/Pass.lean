import GMP.Time.Search.Semantic
import UMP.HIHitPrefix

/-!
# The last successful round

The state immediately before the successful round is available by
running the shorter prefix on exactly the same input. A transition at
a first live key is sufficient for any invariant of that last round.
-/

namespace GMP.Search

open GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

variable {K S V : Type} [LinearOrder K] {A : Grid K S V} {s : S}

private theorem pass_aux (L : A.Law) (P : S → Prop)
    (step : ∀ s k, A.inv s → A.First s k → P s → P (A.act k s).state)
    (xs : List K) (sorted : xs.Pairwise (· < ·))
    (sub : ∀ a ∈ xs, a ∈ A.keys)
    (suffix : ∀ a ∈ xs, ∀ j ∈ A.keys, a < j → j ∈ xs)
    (all : ∀ k, A.live s k → k ∈ xs) (good : A.inv s) (init : P s) :
    P (scan A.act xs s).state := by
  induction xs generalizing s with
  | nil => exact init
  | cons k xs ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp sorted
    have sub' : ∀ a ∈ xs, a ∈ A.keys := fun a h => sub a (List.mem_cons_of_mem _ h)
    have suffix' : ∀ a ∈ xs, ∀ j ∈ A.keys, a < j → j ∈ xs := by
      intro a ha j hj gt
      have mem := suffix _ (List.mem_cons_of_mem k ha) j hj gt
      exact (List.mem_cons.mp mem).resolve_left ((before a ha).trans gt).ne'
    rw [scan]
    by_cases b : A.live s k
    · have f : A.First s k := by
        refine ⟨b,?_⟩
        intro j hj
        rcases List.mem_cons.mp (all j hj) with rfl|h
        · exact le_rfl
        exact (before _ h).le
      have next := step s k good f init
      cases a : A.act k s with
      | hit =>
        rw [a] at next
        exact next
      | done t =>
        rw [a] at next
        obtain ⟨ok,later⟩ := L.advance good f a
        have all' : ∀ j, A.live t j → j ∈ xs := by
          intro j h
          have old := suffix k List.mem_cons_self j (L.covered ok h) (later _ h)
          exact (List.mem_cons.mp old).resolve_left (later _ h).ne'
        exact ih tail sub' suffix' all' ok next
    rw [L.miss good (sub _ List.mem_cons_self) b]
    exact ih tail sub' suffix'
      (fun _ h => (List.mem_cons.mp (all _ h)).resolve_left (fun e => b (e ▸ h))) good init

theorem pass (L : A.Law) (P : S → Prop)
    (step : ∀ s k, A.inv s → A.First s k → P s → P (A.act k s).state)
    (good : A.inv s) (init : P s) :
    P (scan A.act A.keys s).state :=
  pass_aux L P step A.keys L.sorted (fun _ m => m) (fun _ _ _ h _ => h)
    (fun _ h => L.covered good h) good init

namespace FinalRound

theorem last (m : Model S V) {k j : ℕ} {s t : S} {x y : V}
    (hit : m.rounds k s = .hit t j x y) :
    ∃ u, m.rounds j s = .done u ∧ m.round j u = .hit t j x y := by
  induction k with
  | zero => simp [Model.rounds,sweep] at hit
  | succ k ih =>
    change (m.rounds k s).next (m.round k) = _ at hit
    cases e : m.rounds k s with
    | done u =>
      rw [e,Result.next] at hit
      have tag := m.round_tag k u
      rw [hit] at tag
      have eq : j = k := tag
      subst j
      exact ⟨u,e,hit⟩
    | hit u i a b =>
      rw [e,Result.next] at hit
      exact ih (e.trans hit)

variable {n m k j : ℕ} {t : State (Node n m) Bit} {x y : Node n m}
    {B : UMP.PairMatrix Bit n m} {sel : UMP.Selection m}

theorem before_hit (hs : UMP.Independent B sel)
    (hit : (Reverse.execute B sel (2*m+n) k).1 = .hit t j x y) :
    j < k ∧ (Reverse.execute B sel (2*m+n) (j+1)).1 = .hit t j x y ∧
      ∃ u, (Reverse.execute B sel (2*m+n) j).1 = .done u ∧
        (machine B sel).Ready (valid B sel) j u ∧ (machine B sel).round j u = .hit t j x y := by
  have e := (rounds_eq hs k).trans hit
  obtain ⟨u,d,h⟩ := last _ e
  refine ⟨((machine B sel).hit_prefix e).1,?_,u,(rounds_eq hs j).symm.trans d,?_,h⟩
  · rw [← rounds_eq hs]
    change ((machine B sel).rounds j (initial B sel)).next _ = _
    rw [d]
    exact h
  have r := initial_ready B sel
  have ready := (law hs).rounds_spec r.good r.fits j
  rw [d] at ready
  exact ready

end FinalRound
end GMP.Search
