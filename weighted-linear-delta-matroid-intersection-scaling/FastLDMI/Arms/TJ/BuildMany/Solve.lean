import FastLDMI.Arms.TJ.BuildMany.Empty

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace BuildMany

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s D : Finset V} {r : V → K} {j k : V}
    {C : V → V → K} {l : List V}
    {n c b f q : ℕ} {v : Fin n → V → K} {z : Fin n → Finset V}
    {L : List (Band (Fin n) V K)} {N : List (Loom.Block V K)}
    {J : V → Board (Fin n) K} {T : List (Fin n × Fin n)}
    {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : Fin n → Fin n → K} {S : Finset (Lane.Idx A (Fin n))}
    {a₀ : A} {a : Finset (Fin n)} {axis : Axis A}
    {W : List (Label (Lane.Idx A (Fin n)) K)}
    {o : Order (Lane.Idx A (Fin n))} {mask : ℕ → Bool}
    {F G : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Lane Loom Queue

variable {x : V} {P : List (Site V K)} {y : Many.Extended.Reply V K} {k u : ℕ}
open Gather

variable [DecidableEq K]

def cost (k : ℕ) := Seed.budget k + Tree.work k k + Tree.port k + 21000000

def fee := steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.write,.write,.write,.write]

inductive Solve (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ)
    (s D : Finset V) (m : V → V) (C : V → V → K) :
    List V → Many.Extended.Reply V K → ℕ → Prop
  | nil : Solve d h B k s D m C [] empty fee
  | cons {x l P N a b c y} :
      Seed.Split d h B k s D P a →
      Tree.Forest d h B k D m P N b →
      Bake d s D m x l N (panel d B s D m x l C N s.card) y c →
      Solve d h B k s D m C (x::l) y (fee+a+b+c)

theorem Solve.same {y' : Many.Extended.Reply V K}
    (a : Solve d h B k s D m C l y q) (b : Solve d h B k s D m C l y' f) :
    y = y' ∧ q = f := by
  cases a with
  | nil => cases b;exact ⟨rfl,rfl⟩
  | cons t w m =>
    cases b with
    | cons t' w' m' =>
      obtain ⟨rfl,rfl⟩ := t.same t'
      obtain ⟨rfl,rfl⟩ := w.same w'
      obtain ⟨rfl,rfl⟩ := m.same m'
      exact ⟨rfl,rfl⟩

theorem cost_bound {l : ℕ} (a : q ≤ Seed.budget k*n^2+13)
    (b : f ≤ Tree.work k k*n^2+11*n+3)
    (g : u ≤ Many.bill (Tree.port k+20000600) n l) :
    fee+q+f+u ≤ Many.bill (cost k) n l := by
  unfold Many.bill at g ⊢
  rw [cost,show fee = 20 from rfl]
  ring_nf at g a b ⊢
  omega

end BuildMany

end
end FastLDMI.Arms.TJ
