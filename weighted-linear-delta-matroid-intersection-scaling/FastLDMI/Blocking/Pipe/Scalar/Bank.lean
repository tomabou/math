import FastLDMI.Blocking.Pipe.Scalar.CompiledSearch

/-! Instantiate the closed search with the finite bank of public ordinals, private labels, copies and serial numbers. The filter and queue are chosen before any trial outcome is known. -/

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

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {limit mask n₁ n₂ budget path lo hi index amount : ℕ}
    {w₀ : Assembly I P}
    {script : Script X K D W w₀.stack}
    {logs : List (Ledger I D)} {times : List (Spool.Bill I × ℕ)}

variable {bids : List (Bid D I K)} {out : Ending D link} {loads : List Census}
    {m₀ : Bool} {port : Ports X} {stamp : ℕ → X}

variable {width depth : ℕ}

theorem serial_stable (n cap : ℕ) (i : ℕ) (h : i ≥ (Bank.order n cap).axis.len) :
    (Bank.ports n cap).serial i = (Bank.ports n cap).serial (Bank.order n cap).axis.len := by
  have a : (Bank.order n cap).axis.len = Bank.size n cap := by
    rw [Axis.length_eq,Fintype.card_fin]
  have v : serialBudget cap ≤ (Bank.order n cap).axis.len := by rw [a,Bank.size];omega
  have e := v.trans h
  simp [Bank.ports,Bank.numbers,not_lt.mpr v,not_lt.mpr e]

theorem stamp_stable (n cap : ℕ) (i : ℕ) (h : i ≥ (Bank.order n cap).axis.len) :
    Bank.stampAt n cap i = Bank.stampAt n cap (Bank.order n cap).axis.len := by
  have a : (Bank.order n cap).axis.len = Bank.size n cap := by
    rw [Axis.length_eq,Fintype.card_fin]
  have v : Bank.spare n cap ≤ (Bank.order n cap).axis.len := by
    rw [a,Bank.size,Bank.block];omega
  have e := v.trans h
  simp [Bank.stampAt,not_lt.mpr v,not_lt.mpr e]

def zone (o : Arms.Dag.Order I) (A : I → I → K) (S L : Finset I) (φ : I → I)
    (cap : ℕ) (mode : Bool) : Zone I (Bank.Label (Fintype.card I) cap) K :=
  ⟨Bank.machine o φ cap,L,S,∅,A,.resident,mode,Bank.ports _ cap,Bank.stampAt _ cap,
    serial_stable _ _,stamp_stable _ _⟩

def memoryWidth (n cap : ℕ) := 11*n + 43*cap + 25

theorem zone_size : (zone o A S L φ cap m₀).size = memoryWidth (Fintype.card I) cap := by
  unfold Zone.size
  have : (zone o A S L φ cap m₀).backend.work = 0 := rfl
  rw [this,Axis.length_eq,Axis.length_eq,Fintype.card_fin,Bank.size_eq]
  unfold memoryWidth;omega

def forward (o : Arms.Dag.Order I) (A : I → I → K) (S L : Finset I) (φ : I → I)
    (width depth cap k limit : ℕ) (mode : Bool) (bids : List (Bid D I K)) :=
  select (zone o A S L φ cap mode) (Bank.list _ cap) (Bank.rows (L \ S) width depth)
    cap k limit bids

theorem forward_spec (g : Guide A S L) (v : Palette A S L φ)
    (w : Fintype.card I ≤ width * depth)
    (n : 2 * Fintype.card I + 2 * bids.length + depth ≤ cap) (e : 0 < limit)
    (o : Arms.Dag.Order I) (k : ℕ) (mode : Bool) :
    ∃ (out : Ending D (Bank.program o A S L φ width depth cap)), ∃ loads bill,
      Bank.Period o A S L φ width depth cap bids out ∧
      Timed mode (Bank.machine o φ cap) A S L (Bank.list _ cap) (Bank.ports _ cap)
        cap (Bank.rows (L \ S) width depth) (Bank.stampAt _ cap) bids out loads bill ∧
      Found k limit depth (memoryWidth (Fintype.card I) cap) (Fintype.card I) bids out bill
        (forward o A S L φ width depth cap k limit mode bids) := by
  obtain ⟨out,z,_⟩ := Bank.period g v w n o
  have u := Bank.program_valid (o:=o) (cap:=cap) g v w
  have y : 2*Fintype.card I + 2*bids.length + (Bank.rows (L \ S) width depth).length ≤ cap := by
    rw [Bank.rows_length];exact n
  obtain ⟨ld,b,t⟩ := timed u g v Bank.sockets (Bank.stamps (by omega)) y z mode
  have a := select_spec (zone o A S L φ cap mode) t z u y k e
  rw [Bank.rows_length,zone_size,Axis.length_eq] at a
  exact ⟨out,ld,b,z,t,a⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
