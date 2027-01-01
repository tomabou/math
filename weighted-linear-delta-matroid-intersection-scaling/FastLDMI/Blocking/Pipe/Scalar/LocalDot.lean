import FastLDMI.Blocking.Pipe.Scalar.Cluster

/-! A pending diagonal tile. Each delayed contribution reads two factor handles and two scalars. List nodes are shared across the affected live columns. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

abbrev PairTerm (I K : Type) := (I → K) × (I → K)

def dotRead (x i : I) (b : K) : List (PairTerm I K) → Result K
  | [] => ⟨b,1+1⟩
  | t::ts =>
    let r := dotRead x i b ts
    ⟨r.value + t.1 i * t.2 x,
      1+2+2+2+1+1+4+1+r.cost+1⟩

theorem dotRead_value (x i : I) (b : K) (ts : List (PairTerm I K)) :
    (dotRead x i b ts).value = b + (ts.map (fun t => t.1 i * t.2 x)).sum := by
  induction ts with
  | nil => simp [dotRead]
  | cons t ts ih =>
    simp only [dotRead,ih,List.map_cons,List.sum_cons]
    abel

theorem dotRead_time (x i : I) (b : K) (ts : List (PairTerm I K)) :
    (dotRead x i b ts).cost = 15*ts.length+2 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [dotRead,ih,List.length_cons]
    omega

structure DelayedTile (A : I → I → K) where
  live : Finset I
  band : I → ℕ
  base : I → I → K
  terms : I → List (PairTerm I K)
  width : ℕ
  height : ℕ
  narrow : ∀ x ∈ live, (live.filter (fun i => band i = band x)).card ≤ width
  shallow : ∀ x ∈ live, (terms x).length ≤ height
  physical : ∀ x ∈ live, ∀ i ∈ live, band i = band x →
    base x i + ((terms x).map (fun t => t.1 i * t.2 x)).sum = A x i

inductive Backend (A : I → I → K)
  | resident
  | delayed (t : DelayedTile A)

namespace Backend

def work : Backend A → ℕ
  | .resident => 0
  | .delayed t => t.width*(t.height+1)

def region (x : I) : Backend A → Finset I
  | .resident => ∅
  | .delayed t => if x ∈ t.live then t.live.filter (fun i => t.band i = t.band x) else ∅

def height : Backend A → ℕ
  | .resident => 0
  | .delayed t => t.height

def read (x i : I) : Backend A → Result K
  | .resident => ⟨A x i,1+2+1⟩
  | .delayed t =>
    if x ∈ t.live ∧ i ∈ t.live ∧ t.band i = t.band x then
      let q := dotRead x i (t.base x i) (t.terms x)
      ⟨q.value,1+4+4+1+2+1+4+q.cost+1⟩
    else ⟨A x i,1+4+4+1+2+1⟩

theorem read_value (b : Backend A) (x i : I) : (b.read x i).value = A x i := by
  cases b with
  | resident => rfl
  | delayed t =>
    simp only [read,dotRead_value]
    split
    next h => exact t.physical _ h.1 _ h.2.1 h.2.2
    rfl

theorem read_delayed {t : DelayedTile A} {x i : I}
    (h : x ∈ t.live) (v : i ∈ t.live) (e : t.band i = t.band x) :
    (Backend.delayed t).read x i =
      let q := dotRead x i (t.base x i) (t.terms x)
      ⟨q.value,1+4+4+1+2+1+4+q.cost+1⟩ := by
  rw [read,if_pos ⟨h,v,e⟩]

end Backend

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
