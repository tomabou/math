import FastLDMI.Blocking.Pipe.Tier.ChordDemand

/-! # Decode a join only once when its output matters -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}


def active (v : Bool) : Gate I → Result (Option (ℕ × ℕ))
  | .join a b => ⟨if v then some (a,b) else none,
      readNode 2 + test1 + formNode 2 + formNode 1 + produce 1⟩
  | _ => ⟨none, readNode 1 + formNode 0 + produce 1⟩

theorem active_cost (z : Bool) (e : Gate I) : (active z e).cost ≤ 24 := by
  cases e <;> simp only [active] <;> scalar_charges

theorem absent {χ : I → I} (h : (active (p g.length) e).value = none) :
    Demand (e::g) p (SameClass χ) ↔ Demand g p (SameClass χ) := by
  rw [demand_cons]
  refine and_iff_right_of_imp ?_
  intro _ v
  cases e with
  | empty => exact constant_nil χ
  | atom i => exact constant_single χ i
  | join a b => simp [active,v] at h

theorem present (h : (active (p g.length) e).value = some (a,b)) :
    p g.length = true ∧ e = Gate.join a b := by
  cases e with
  | empty | atom => simp [active] at h
  | join u v =>
    cases hp : p g.length <;> simp [active,hp] at h
    exact ⟨rfl,by rw [h.1,h.2]⟩

theorem spread (x : a < g.length) (y : b < g.length) (v : p g.length = true)
    (d : Demand (Gate.join a b::g) p (· ⊆ T)) :
    Circuit.eval g a ⊆ T ∧ Circuit.eval g b ⊆ T ∧ Demand g (both p a b) (· ⊆ T) := by
  obtain ⟨u,l⟩ := demand_cons.mp d
  have h := u v
  obtain ⟨h₁,h₂⟩ := union_subset_iff.mp h
  exact ⟨h₁,h₂,(demand_both x y).mpr ⟨h₁,h₂,l⟩⟩

theorem require_iff (x : a < g.length) (y : b < g.length) (v : p g.length = true)
    (z : Tracks g t) (χ : I → I) :
    Demand (Gate.join a b::g) p (SameClass χ) ↔
      EqualAt χ (t a) (t b) ∧ Demand g (both p a b) (SameClass χ) := by
  rw [demand_cons,demand_both x y,Gate.run,same_join (z _ x) (z _ y)]
  simp only [v,forall_true_left]
  tauto

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
