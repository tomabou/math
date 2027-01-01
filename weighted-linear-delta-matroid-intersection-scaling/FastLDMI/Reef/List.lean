import FastLDMI.Wave.Start

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Reef
open Arms Dag TJ TJ.Cull Wave
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar

variable {E : Type} {l t : List E} {d : E → Column I K} {f : E → Bool}
    {r : Note I K} {w u : List (E × Note I K)} {e : E}
    {m a a' : ℕ} {s' z' : State I}


def overhead := steps [.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
  .read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,.read,
  .write,.write,.write,.write,.write,.write,.jump]

/-- The column and visibility tables are indexed by the input keys.
Each iteration uses a constant number of entries and one temporary column. -/
inductive Walk (o : Order I) (C : Board I K) (A : Finset I) (p k : I)
    (d : E → Column I K) (f : E → Bool) : State I → List E →
      List (E × Note I K) → State I → ℕ → Prop
  | nil {s} : Walk o C A p k d f s [] [] s (steps [.read,.jump,.read,.write,.write,.write])
  | cons {s e r u a l w z b} : Run o C A p k s (d e) (f e) r u a →
      Walk o C A p k d f u l w z b →
      Walk o C A p k d f s (e::l) ((e,r)::w) z (overhead+a+b)

inductive Log (C : Board I K) (A : Finset I) (p k : I)
    (d : E → Column I K) (f : E → Bool) : State I →
      List (E × Note I K) → State I → ℕ → Prop
  | nil {s} : Wave.Valid C A k s → Log C A p k d f s [] s 0
  | cons {s e r u a w z b} : Stamp C A p k s (d e) (f e) r u a →
      Log C A p k d f u w z b →
      Log C A p k d f s ((e,r)::w) z (a+b)

theorem Walk.same (h : Walk o C A p k d f s l w z a)
    (g : Walk o C A p k d f s l u z' a') : w = u ∧ z = z' ∧ a = a' := by
  induction h generalizing u z' a' with
  | nil => cases g;exact ⟨rfl,rfl,rfl⟩
  | cons v _ ih =>
    cases g with
    | cons b q =>
      obtain ⟨rfl,rfl,rfl⟩ := v.same b
      obtain ⟨rfl,rfl,rfl⟩ := ih q
      exact ⟨rfl,rfl,rfl⟩

def cost (I : Type) [Fintype I] := 400000*(Fintype.card I+1)

theorem execute (o : Order I) (b : Dock C A p k) (h : Wave.Valid C A k s)
    (j : ∀ e ∈ l, New A k (d e) (lit (d e))) (f : E → Bool) :
    ∃ w z a m, Walk o C A p k d f s l w z a ∧ w.map Prod.fst = l ∧
      Log C A p k d f s w z m ∧ a ≤ cost I * (m + l.length + 1) := by
  induction l generalizing s with
  | nil => exact ⟨_,_,_,_,.nil,rfl,.nil h,by simp [cost,steps];omega⟩
  | cons e l ih =>
    obtain ⟨r,u,a,m,h,g,t⟩ := Wave.execute b h (j _ (.head _)) (f e) o
    obtain ⟨w,z,a',m',h',e',g',t'⟩ := ih g.valid (fun _ v => j _ (.tail _ v))
    refine ⟨_,_,_,_,.cons h h',by simp [e'],.cons g g',?_⟩
    simp only [overhead,steps,List.length_cons,List.length_nil,Wave.fee,cost] at t t' ⊢
    ring_nf at t t' ⊢;omega


end
end FastLDMI.Reef
