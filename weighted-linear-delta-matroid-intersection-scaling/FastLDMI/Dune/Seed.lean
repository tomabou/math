import FastLDMI.Dune.Batch
import FastLDMI.Pulse.Task

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dune
open Arms Polar Port Gale Coast Arms.TJ
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u d H δ : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {k₀ n n' n₁ n₂ : ℕ} {v : Axis V}
open Coordinates Dag Scalar

variable [DecidableEq K]


open Loom
variable {N₀ : List (Block V K)} {c : ℕ} {w : Many.Extended.Solver V K}
    {o : Many.Extended.Reply V K} {F : TF.Book V K n} {j₀ : Fin n → V}

structure Grown (h q : V → V) (B : Matrix V V K) (A : Site V K) (p : V)
    (H δ : Finset V) (m : V → V) (l r : List V) (k c : ℕ)
    (N : List (Block V K)) (t : Finset V) (o : Many.Extended.Reply V K)
    (F : TF.Book V K n) (j₀ : Fin n → V) : Prop extends
      Input h q B A p H δ m l r k where
  firm : Firm h q B A p H δ m l r k N t
  book : Many.Rule q B t ∅ m l B F j₀
  hidden : Hidden (erased δ m t) F o.omitColumn
  mono : ∀ Q, Colors B univ Q → ∀ i, Mono t Q (F.arm i)
  good : Many.Good o.toAnswer (project (erased δ m t) F) j₀ c t.card l.length

def bill (k c : ℕ) := fee k + c + 60

abbrev Data (V K : Type) := List (Block V K) × Finset V × Many.Extended.Reply V K
abbrev Arg (V K : Type) := List V × List V × (V → V) × (V → V) × Matrix V V K ×
  Site V K × V × Finset V × Finset V × (V → V)

inductive Begin (v : Axis V) (k : ℕ) (w : Many.Extended.Solver V K) :
    Arg V K → Data V K → ℕ → Prop
  | run {l r h q B A p H δ m N t o n u} :
      Grow v k l r h q B A p H δ m N t n →
      w (q,B,t,δ,m,l,B) o u →
      Begin v k w (l,r,h,q,B,A,p,H,δ,m) (N,t,o)
        (n+u+steps [.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,
          .read,.read,.read,.write,.write,.write,.write,.write,.write,.write,.write,
          .jump,.read,.read,.read,.jump,.write,.write,.write,.write,.write])

theorem det (v : Axis V) (k : ℕ) (d : w.Deterministic) :
    Scaling.Task.Deterministic (Begin v k w) := by
  intro a b c n m x y
  cases x with | run t u =>
    cases y with | run t' u' =>
      obtain ⟨rfl,rfl,rfl⟩ := t.unique t'
      obtain ⟨rfl,rfl⟩ := d u u'
      exact ⟨rfl,rfl⟩

def empty (V K : Type) : Many.Extended.Reply V K :=
  ⟨⟨0,fun _ => ⟨[],0⟩,fun _ _ _ => False⟩,fun _ => false⟩

def plant (v : Axis V) (k : ℕ) (w : Many.Extended.Solver V K) (d : w.Deterministic)
    (x : Arg V K) := Pulse.call (Begin v k w) (det (w:=w) v k d) x ([],∅,empty V K)


end
end FastLDMI.Dune
