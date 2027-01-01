import FastLDMI.Window.Tourney.Open

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
variable {V : Type} [DecidableEq V]
  {A B C : Finset (V × V)} {q : V → ℤ} {i j k : V}
  {s t : List V} {r h : V × V} {a b n d : ℕ}
  {u l : ℤ} {z : Option (V × V)} {g : V → V → Result ℤ}
variable {x y : Heap V}

variable {test : V × V → Result Bool}

/-- A failed event with key before the cap is either impossible or the
exact first obstruction. Ties on the boundary need no inspection. -/
def discover (g : V → V → Result ℤ) (test : V × V → Result Bool) (u : ℤ) :
    ℕ → Heap V → Result ℤ
  | 0,_ => ⟨u,steps [.read,.jump,.read,.write]⟩
  | n+1,x =>
    match peek x with
    | none => ⟨u,steps [
      .read,.jump,.read,.jump,.read,.read,.read,.jump,.jump,.write]⟩
    | some r =>
      let l := g r.1 r.2
      if u ≤ l.value then ⟨u,l.cost+steps [
        .read,.jump,.read,.jump,.read,.read,.read,.jump,.jump,.write,
        .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
        .read,.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩
      else
        let q := test r
        if q.value then ⟨l.value,l.cost+q.cost+
          steps [
            .read,.jump,.read,.jump,.read,.read,.read,.jump,.jump,.write,
            .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
            .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
            .read,.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩
        else
          let h := pop g x
          let y := discover g test u n h.value
          ⟨y.value,l.cost+q.cost+h.cost+y.cost+
            steps [
              .read,.jump,.read,.jump,.read,.read,.read,.jump,.jump,.write,
              .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
              .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
              .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
              .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
              .read,.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩

def visited (g : V → V → Result ℤ) (A : Finset (V × V)) (l : ℤ) :=
  A.filter fun r => key g r ≤ l

structure Frontier (g : V → V → Result ℤ) (test : V × V → Result Bool) (A : Finset (V × V))
    (u l : ℤ) : Prop where
  limit : l ≤ u
  stopped : l = u ∨ ∃ r ∈ A, key g r = l ∧ (test r).value = true
  safe : ∀ r ∈ A, key g r < l → (test r).value = false

theorem Frontier.lower {u₀ : ℤ} (p : Frontier g test A u l) (k : u₀ ≤ u)
    (e : ∀ j ∈ A, u₀ ≤ key g j) : u₀ ≤ l := by
  rcases p.stopped with rfl|⟨r,t,h,-⟩
  · exact k
  rw [←h];exact e _ t

theorem Frontier.restore (p : Frontier g test (A.erase r) u l) (k : (test r).value = false) :
    Frontier g test A u l := by
  refine ⟨p.limit,?_,?_⟩
  · rcases p.stopped with h|⟨j,t,e,b⟩
    · exact .inl h
    exact .inr ⟨j,(mem_erase.mp t).2,e,b⟩
  intro j w h
  by_cases q : j = r
  · subst j;exact k
  exact p.safe j (mem_erase.mpr ⟨q,w⟩) h

theorem count (e : r ∈ A) (b₀ : key g r ≤ l) :
    (visited g (A.erase r) l).card + 1 = (visited g A l).card := by
  have y : visited g (A.erase r) l = (visited g A l).erase r := by
    ext j;simp [visited,and_assoc]
  rw [y]
  exact card_erase_add_one (mem_filter.mpr ⟨e,b₀⟩)

end Tourney

end
end FastLDMI.Gliding
