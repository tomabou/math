import FastLDMI.Window.Lift

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {a b : Option V} {m n : ℕ} {f : V → K} {c : K}
  {d : V → ℕ} {P : Finset V} {r : ℕ → ℕ} {q : Option V → ℕ}

/-! # The labels used throughout the next positive time interval -/

def extra (s : State V K) : Option V → Prop
  | none => False
  | some j => ∃ i, 0 < s.stamp i ∧ s.coeff i ≠ 0 ∧ s.side i = j ∧ s.tag i ≠ j

def provisional (s : State V K) (c : K) (f : V → K) : Option V → K
  | none => c
  | some j => s.readout f j

def permanent (s : State V K) (D : Data V K) (c : K) (f : V → K) : Option V → K
  | none => c
  | some j => f j - s.label D j * f (s.tag j)

theorem inserted (h : s.Closed M) (e : extra s (some j)) :
    s.mode j = .full ∧ 0 < s.stamp j ∧ ∃ i, 0 < s.stamp i ∧
      s.tag j = s.tag i ∧ s.tag i ≠ j := by
  obtain ⟨i,k,n,u,t⟩ := e
  have g := h.valid.local_col k
  rw [u] at g
  have a : s.mode i = .full := by
    by_contra p
    exact n (h.valid.shape.unmoved p)
  have f := (State.has_tag g).1.trans a
  exact ⟨f,h.ready (Or.inr ⟨f,g ▸ t⟩),_,k,g,t⟩

theorem recurrence (h : s.Valid M) (u : 0 < s.stamp i) (f : V → K) (c : K) :
    provisional s c f (some i) = permanent s D c f (some i) -
      s.coeff i * permanent s D c f (some (s.side i)) := by
  simp only [provisional,State.readout,permanent,h.local_col u]
  by_cases p : s.mode i = .full
  · rw [h.label_col u p]; ring
  rw [h.shape.unmoved p,State.label,if_neg p]; ring

theorem term (h : s.Valid M) (u : 0 < s.stamp i)
    (n : s.coeff i * permanent s D c f (some (s.side i)) ≠ 0) :
    extra s (some (s.side i)) ∧ permanent s D c f (some (s.side i)) ≠ 0 := by
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp n
  refine ⟨⟨i,u,a,rfl,?_⟩,b⟩
  have t : s.mode i = .full := by by_contra p; exact a (h.shape.unmoved p)
  intro e
  apply b
  rw [permanent,← e,h.label_one t,one_mul,h.shape.fix,sub_self]

end
end FastLDMI.Gliding
