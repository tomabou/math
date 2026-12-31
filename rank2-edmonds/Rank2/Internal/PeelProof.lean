import Rank2.Internal.PeelScan

/-! A definite matching after at most 3n scan and removal steps.
No order or tie-breaking parameters are supplied by an existence proof. -/
set_option autoImplicit false
namespace Rank2.Peel
variable {n : ℕ} {G : Graph n}

def Graph.Possible (G : Graph n) := ∃ σ, G.Match σ

def start (o : Fin n) : State n := ⟨Lane.init n,0,false,o⟩

def iterate (G : Graph n) (o : Fin n) : ℕ → State n
  | 0 => start o
  | k+1 => (iterate G o k).advance G o

def answer (G : Graph n) (o : Fin n) : Map n := (iterate G o (3*n)).lane.answer

theorem start_ok (h : G.Possible) (o : Fin n) : State.Valid G (start o) := by
  obtain ⟨σ,hσ⟩ := h
  exact ⟨⟨σ,hσ,fun _ => rfl,by simp [start,Lane.init]⟩,
    by simp [start],by simp [start],by simp [start]⟩

theorem iterate_ok (h : G.Possible) (o : Fin n) (k : ℕ) :
    State.Valid G (iterate G o k) ∧
      k + (iterate G o k).lane.size ≤ (iterate G o k).time+n := by
  induction k with
  | zero =>
    exact ⟨start_ok h o,by simp [iterate,start,Lane.size,Lane.init]⟩
  | succ k ih =>
    obtain ⟨hs,hf⟩ := ih.1.progress o
    rw [iterate]
    exact ⟨hs,by have := ih.2;omega⟩

theorem answer_ok (h : G.Possible) (o : Fin n) : G.Match (answer G o) := by
  obtain ⟨hh,hk⟩ := iterate_ok h o (3*n)
  obtain ⟨σ,hs⟩ := hh.possible
  have he : σ = answer G o := by
    funext i
    exact hs.agrees i ((hs.alive i).symm.trans (hh.closed _ (by omega)))
  exact he ▸ hs.valid

end Rank2.Peel
