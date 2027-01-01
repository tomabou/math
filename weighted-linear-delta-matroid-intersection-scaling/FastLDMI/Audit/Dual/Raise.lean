import FastLDMI.Audit.Dual.Static

/-!
# A movement bounds its own scalar input

For the issued trial masks, every positive width is applied to at least
one live terminal. This converts a bound on the updated price vector into
one on *each* returned width, including individual and uncapped trials.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Signed

variable {T I K V : Type} {l : Limits} {B : Tree T V} {P : Finset V}
    {ind : Bool} {cap : Option ℕ} {d : V → ℕ} {f : Face T I K} {b : I → ℤ}

def Limits.step (l : Limits) := l.top + l.dual

def WidthBound (l : Limits) (d : V → ℕ) : Prop := ∀ v, (d v : ℤ) ≤ l.step

theorem present [DecidableEq V] {U : Finset T} {h : ℕ} {size : V → ℕ}
    {r : Rule} (ok : B.Ready U) (s : B.Selection U h size r P)
    (v : V) (hv : v ∈ P) : ∃ i ∈ U, B.pos i = v := by
  by_cases one : B.verts.card = 1
  · obtain ⟨i,hi⟩ := card_pos.mp ok.live
    obtain ⟨w,eq⟩ := card_eq_one.mp one
    have x := ok.shape.placed i
    have y := s.subset hv
    rw [eq,mem_singleton] at x y
    exact ⟨i,hi,x.trans y.symm⟩
  · have g : 0 < B.number U v := (ok.shape.degree_pos one (s.subset hv)).trans_le (s.good v hv)
    obtain ⟨i,hi⟩ := card_pos.mp g
    exact ⟨i,(B.mem_here _ _ _).mp hi⟩

variable [Fintype T] [Fintype I] [Field K] [DecidableEq T] [DecidableEq V] [DecidableEq I]
    {A : Mat (Axes T I) K} {D : Data T I} {order : List V}

theorem raised (budget : DataBound l b) (p : Safe l (f.snap B))
    (z : Band l l.rounds (f.snap B)) (ok : Valid A b B f)
    (q : Query D B f P ind cap) (all : ∀ v, v ∈ order)
    (w : B.Width f.chart P ind (B.limit cap order) d) :
    Safe l ((f.raise (B.prices d)).snap (B.shorten d)) ∧ WidthBound l d ∧
    Box (B.prices d) l.step := by
  obtain ⟨_,_,_,sel,_⟩ := q.chosen
  have good := ok.raise all sel.independent w
  have now := p.toReserve.raise ok.shape (w.legal all sel.independent)
  have poss : ∃ f, realization A ∅ f := by rw [realization_empty]; exact ok.feasible
  have out := now.close good.certified poss budget (z.copy rfl) (card_pos.mp q.ready.live)
  have each : WidthBound l d := by
    intro v
    by_cases hv : v ∈ P
    · obtain ⟨i,_,hi⟩ := present q.ready sel v hv
      have upper := out.upper i
      have lower := p.lower i
      simp only [Face.snap,Face.raise,Chart.priceUp,Tree.prices,hi] at upper lower
      unfold Limits.step
      omega
    · rw [w.off _ hv]
      have := l.top_ge
      unfold Limits.step
      omega
  refine ⟨out,each,fun i => ?_⟩
  unfold Tree.prices
  rw [abs_of_nonneg (by omega)]
  exact each _

end FastLDMI.Audit.Dual
