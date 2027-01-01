import FastLDMI.Window.Warm.Capture

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {L : List (Signed V)} {k₀ : V → ℕ}

def ifLive (z : Trace V) (f : V → ℕ) : Signed V → ℕ
  | inl i => if z.on i then f i else 0
  | inr _ => 0

def fee (C : Clerk V K) (z : Trace V) (κ : ℕ) (q : V → ℤ) (s : State V K) (i : V) :=
  (C.issue z i).cost + unit κ * C.fare z q s i

namespace Notebook

def consume (y : Notebook V K) (C : Clerk V K) (z : Trace V) (p : Keys V) (k₀ : V → ℕ) :
    Signed V → Result (Notebook V K)
  | inl i =>
    let r := if z.on i then y.one C z p i else ⟨y,steps [.read,.write]⟩
    ⟨r.value,r.cost+steps [.read,.jump,.read,.read,.read,.read,.jump,
      .read,.read,.read,.read,.read,.jump,.read,.write]⟩
  | inr i =>
    let r := y.save k₀ i
    ⟨r.value,r.cost+steps [.read,.jump,.read,.read,.read,.jump,.read,.write]⟩

def drain (C : Clerk V K) (z : Trace V) (p : Keys V) (k₀ : V → ℕ) :
    List (Signed V) → Notebook V K → Result (Notebook V K)
  | [],y => ⟨y,steps [.read,.jump,.read,.write]⟩
  | i::l,y =>
    let r := y.consume C z p k₀ i
    let t := drain C z p k₀ l r.value
    ⟨t.value,r.cost+t.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.read,
      .read,.jump,.read,.write,.read,.read,.read,.read,.read,.read,.jump,.read,.write]⟩

end Notebook

structure Running (C : Clerk V K) (z : Trace V) (E : Data V K) (M : Model D)
    (q : V → ℤ) (c : ℤ) (p : Keys V) (κ A B : ℕ) (k₀ : V → ℕ) (L : List (Signed V))
    (s : State V K) (y : Notebook V K) : Prop where
  ready : ∃ n P R, Front C z E M q c p κ n P R s y ∧ Kept C z E D s y.marks n ∧
    Queue z k₀ n L ∧ Captured s y.marks k₀ L
  opened : y.agenda.assist.length + (L.map (ifLive z (C.opened z))).sum ≤ A
  jobs : Fintype.card V+y.agenda.jobs.length + (L.map (ifLive z (C.width z))).sum ≤ B

def Processed (C : Clerk V K) (z : Trace V) (E : Data V K) (M : Model D)
    (q : V → ℤ) (c : ℤ) (p : Keys V) (κ A B : ℕ) (k₀ : V → ℕ) (L : List (Signed V))
    (s : State V K) (a : Signed V) (x : Result (Notebook V K)) :=
  ∃ t, Running C z E M q c p κ A B k₀ L t x.value ∧
    Evolve D s t ∧ Progress q s t A B ∧ size s ≤ size t ∧
    x.cost ≤ ifLive z (fee C z κ q s) a + unit κ*((size t-size s)+rate q s t A B)+50

end
end FastLDMI.Gliding
