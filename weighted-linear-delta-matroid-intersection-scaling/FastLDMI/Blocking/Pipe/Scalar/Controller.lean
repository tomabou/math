import FastLDMI.Blocking.Pipe.Scalar.Physical

/-! The two allowed forms of a programmed stage. The branch cursor rebinds its stock register from its own immutable state on each poll. This load and rebind are counted explicitly. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

inductive Controller (w : Zone I X K) : {P Q R : Type} → Driver I P Q R → Type 1
  | regular {P Q R : Type} {p : Driver I P Q R} {n : ℕ} :
      Compiled w n p → n ≤ 59000 → Controller w p
  | credit : Controller w (desk w)

namespace Controller

def read {P Q R} {p : Driver I P Q R} (k : Controller w p) (s : R) (x : P) :
    MM.Result R :=
  match k with
  | .regular c _ => c.read.run (s,x)
  | .credit => (acquireCode w).run (s,x)

def look {P Q R} {p : Driver I P Q R} (k : Controller w p) (s : R) :
    MM.Result (Output I Q R) :=
  match k with
  | .regular c _ => c.look.run s
  | .credit =>
    let v := (inspectCode (w.granted s.1.1)).run s
    ⟨v.value,1+1+1+v.cost⟩

theorem look_eq (k : Controller w p) (s : R) :
    (k.look s).value = report p s := by
  cases k with
  | regular => rfl
  | credit =>
    change inspectB (w.granted s.1.1) s = _
    unfold report desk materialize
    dsimp only
    cases inspectB (w.granted s.1.1) s <;> rfl

theorem read_eq (k : Controller w p) {u : P → R}
    (h : p s = .need u) (x : P) : (k.read s x).value = u x := by
  cases k with
  | regular =>
    change accept _ _ = _
    simp [accept,h]
  | credit =>
    unfold desk materialize at h
    split at h
    · contradiction
    cases h;rfl

theorem look_time (k : Controller w p) (s : R) :
    (k.look s).cost ≤ 60000*w.size := by
  cases k with
  | @regular _ _ _ p n c h => exact (c.look.run_time s).trans (Nat.mul_le_mul_right _ (h.trans (by decide)))
  | credit =>
    have h : ((inspectCode (w.granted s.1.1)).run s).cost ≤ 57000*w.size :=
      (inspectCode (w.granted s.1.1)).run_time s
    have z := w.positive
    simp only [look]
    omega

theorem read_time (k : Controller w p) (s : R) (x : P) :
    (k.read s x).cost ≤ 60000*w.size := by
  cases k with
  | @regular _ _ _ p n c h => exact (c.read.run_time (s,x)).trans (Nat.mul_le_mul_right _ (h.trans (by decide)))
  | credit => exact ((acquireCode w).run_time (s,x)).trans (Nat.mul_le_mul_right _ (by decide))

end Controller

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
