import FastLDMI.Blocking.Pipe.Tier.ChordDecode

/-! # One backward pass propagates marks and emits equality edges -/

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


/-- `n` is a decrementing creation index. The repeated gates in deep
unions are marked by two constant-time writes. Neither child's vector
is copied. An emitted edge is prepended to the suffix output. -/
def back (t : ℕ → Option I) : Circuit I → ℕ → (ℕ → Bool) → Result (List (I × I))
  | [],_,_ => ⟨[], readNode 0 + produce 1⟩
  | e::g,n,p =>
    let i := n-1
    let a := active (p i) e
    let start := readNode 2 + arith1 + fetch1 + callWith 2 + a.cost + readNode 1
    match a.value with
    | none =>
      let y := back t g i p
      ⟨y.value, start + callWith 4 + y.cost + produce 1⟩
    | some (b,c) =>
      let y := back t g i (both p b c)
      let u := addEdge (t b) (t c) y.value
      ⟨u.value,start + fields 2 + 2*store1 + callWith 4 + y.cost +
        2*fetch1 + callWith 3 + u.cost + produce 1⟩

theorem back_ok (s : Circuit.sound g) (z : Tracks g t)
    (d : Demand g p (· ⊆ T)) :
    Inside T (back t g g.length p).value ∧
    ∀ χ, Joined χ (back t g g.length p).value ↔ Demand g p (SameClass χ) := by
  induction g generalizing p with
  | nil => simp [Inside,back,Joined,Demand]
  | cons e g ih =>
    have h := tracks_low z
    simp only [back,List.length_cons,Nat.add_sub_cancel]
    cases f : (active (p g.length) e).value with
    | none =>
      obtain ⟨u,v⟩ := ih s.2 h (demand_cons.mp d).2
      exact ⟨u,fun χ => (v χ).trans (absent f).symm⟩
    | some q =>
      obtain ⟨a,b⟩ := q
      obtain ⟨v,rfl⟩ := present f
      have x : a < g.length := s.1.1
      have y : b < g.length := s.1.2
      obtain ⟨a₁,b₁,d'⟩ := spread x y v d
      obtain ⟨u,w⟩ := ih s.2 h d'
      refine ⟨addEdge_ok (h a x) (h b y) a₁ b₁ u,fun χ => ?_⟩
      exact (addEdge_iff ..).trans ((and_congr_right fun _ => w χ).trans
        (require_iff x y v h χ).symm)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
