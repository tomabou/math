import FastLDMI.Blocking.Pipe.Tier.ChordAward

/-! # Recovered labels and period accounting -/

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

open Numeric Numeric.Power
variable {δ : ℕ} {α β : Type} {R : Finset I} {xs : List I}

variable {w : Bins I} {P Q : Finset I} {p₀ : Plan I K} {q₀ : LayoutPlan I K}

open RestorePlan
variable [Fintype I]

variable {X : Type} [LinearOrder X] [Fintype X] {d₀ : Memo.Link X I K}
    {out : Ending D d₀} {b₀ : Lite.Chart D I K}


structure Keys (I : Type) where
  tips : ℕ → Option I
  bins : Bins I

def resolve (r : Room o) (T : Finset I) (φ : I → I) (b : Lite.Chart D I K) :
    Result (Keys I) :=
  let p := trace b.board b.roots
  let q := classes r T φ p.value.2
  ⟨⟨p.value.1,q.value⟩,fields 2 + callWith 2 + p.cost + fields 2 + callWith 4 +
    q.cost + produce 2⟩

def update (out : Ending D d₀) (χ : I → I) := { out with colors := χ }

theorem resolve_ok (r : Room o) (d : Guide A S L) (p : Palette A S L φ)
    (v : VerifiedPeriod A S L φ out)
    (h : b₀.Encodes A S L φ out.colors out.winner) :
    let u := (resolve r (L \ S) φ b₀).value
    Layout (L \ S) u.bins ∧ Tracks b₀.board u.tips ∧
      b₀.Selects (L \ S) u.bins.color out.winner ∧
      VerifiedPeriod A S L φ (update out u.bins.color) := by
  obtain ⟨z,w,t⟩ := trace_ok h.safe.circuit h.safe.live
  obtain ⟨l,c,m⟩ := classes_ok (canonical p) w r
  obtain ⟨p',e,j,k⟩ := color_ok d p h c
    (fun y => (m y).trans (and_congr_right fun _ => t y))
  refine ⟨l,z,k,p',e,v.rejects,v.won,?_⟩
  exact (Nat.add_le_add_left (smaller j (canonical v.final)) _).trans v.cost

theorem resolve_cost (r : Room o) (T : Finset I) (φ : I → I) (b : Lite.Chart D I K) :
    (resolve r T φ b).cost ≤
      720*r.term*b.size + 256*b.size + 800*(o.axis.len+1) := by
  obtain ⟨l,t⟩ := trace_cost b.board b.roots
  have u := classes_cost r T φ (trace b.board b.roots).value.2
  have v := Nat.mul_le_mul_left (720*r.term) (l.trans (show b.board.length ≤ b.size by
    rw [Lite.Chart.size];omega))
  have y : b.board.length + b.roots.length ≤ b.size := Nat.le_add_right ..
  simp only [resolve]
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
