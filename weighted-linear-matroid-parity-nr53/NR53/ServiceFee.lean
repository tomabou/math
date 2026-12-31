import NR53.Route

/-! A single code must implement the service for *every* valid
entry. Only the two masks and their numerical chart are available. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {b u v : Answer} {f : Service F} {y : Fragment}
variable [DecidableEq F] {W : Input F → ℝ} {s : ℝ} {I : Type*} {Z : I → ℝ}

abbrev Entry (F : Type) [Field F] := {a : State F // Valid a ∧ 0 < a.1.rows}

def entry (a : State F) := (a,Swap.data a.1 a.2)

def price (P : ℕ) (W : Input F → ℝ) (a : State F) (y : Fragment) :=
  (size P y.1:ℝ)*W a.1

structure Charged (s : ℝ) (W : Input F → ℝ) (f : Service F) : Prop where
  square : ProductSpec F (s+1/4) (fun n b => b ≤ n)
  thin : ProductSpec F s Thin
  power : 2 ≤ s
  cover : ∀ x : Input F, 0 < x.rows → Greedy.rate s x ≤ W x
  code : Paid F (fun a : Entry F => entry a.val)
    (fun a => f.run a.val) (fun a => price (f.capacity a.val.1.rows) W a.val (f.run a.val))

namespace Charged
variable (z : Charged s W f)
include z

theorem paid (x : I → Input F) (u : I → Answer)
    (v : ∀ i, Valid (x i,u i)) (p : ∀ i, 0 < (x i).rows)
    (le : ∀ i, price (f.capacity (x i).rows) W (x i,u i) (f.run (x i,u i)) ≤ Z i) :
    Paid F (fun i => entry (x i,u i)) (fun i => f.run (x i,u i)) Z :=
  (z.code.pull (fun i : I => ⟨(x i,u i),v i,p i⟩)).mono le

theorem rows (p : 0 < x.rows) : (x.rows:ℝ) ≤ W x :=
  (Greedy.rate_at_least p z.power).trans (z.cover x p)

theorem one (p : 0 < x.rows) : 1 ≤ W x :=
  (show (1:ℝ) ≤ x.rows from by exact_mod_cast p).trans (z.rows p)

theorem pairs (p : 0 < x.rows) : (x.pairs:ℝ) ≤ W x :=
  (box_le p (p.trans_le (show x.rows ≤ spanSize x from Nat.le_add_right _ _)) le_rfl
    (show x.pairs ≤ spanSize x by unfold spanSize;omega) (wide_cover p z.power)).2.1.trans
    (z.cover x p)

theorem paid_change (x : I → Input F) (u : I → Answer) (y : I → Fragment)
    (b : I → Answer) (L : I → ℕ)
    (o : ∀ i, Offers (f.capacity (x i).rows) (x i) (u i) (y i)) (g : ∀ i, halt (x i) (b i) (L i) (y i) ≠ true)
    (p : ∀ i, 0 < (x i).rows)
    (le : ∀ i, (1+(width (y i):ℝ)/Real.sqrt (x i).rows)*W (x i) ≤ Z i) :
    Paid F (fun i => (x i,u i,Swap.data (x i) (u i),(y i).2.2))
      (fun i => Swap.data (x i) (y i).2.2) Z := by
  have t := fun i => passage (o i) (g i)
  apply (Swap.paid_data z.square z.thin z.power x u (fun i => (y i).2.2)
    (fun i => width (y i)) (fun i => (t i).1) (fun i => (t i).2)).mono
  exact fun i => (mul_le_mul_of_nonneg_left (z.cover _ (p i)) (by positivity)).trans (le i)

end Charged
end Route
end NR53.Ordinary
