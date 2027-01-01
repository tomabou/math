import FastLDMI.Dune.Paint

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

/-- The splitting of the first output list into L and a singleton
is a traversal, followed by two list copies for concatenation. -/
inductive Draft (v : Axis V) (k₀ : ℕ) (l r : List V) (h q : V → V)
    (B : Matrix V V K) (A : Site V K) (p : V) (H : Finset V) :
    List (Site V K) → Finset V → ℕ → Prop
  | run {L X P N s t i j u} :
      Gale.Run v (p::l) r h B A.zone (pivot v p K).val (L ++ [X]) t i →
      Pour v q B t (B p) P s j →
      Seed.Split v q B k₀ s ∅ N u →
      Draft v k₀ l r h q B A p H (L ++ P ++ N) (without v X.zone H).val.1
        ((pivot v p K).time+i+j+u+(without v X.zone H).time+
          TF.emitCost (L ++ [X])+TF.emitCost L+TF.emitCost L+TF.emitCost P+
          steps [.read,.read,.jump,.read,.read,.read,.read,.write,.write,.jump,
            .read,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,
            .jump,.read,.jump,.read,.jump,.read,.jump,.read,.write,.write])

theorem Draft.same (z : Draft v k₀ l r h q B A p H P t n)
    (y : Draft v k₀ l r h q B A p H R u n') : P = R ∧ t = u ∧ n = n' := by
  cases z with
  | run a b c =>
    cases y with
    | run x y z =>
      obtain ⟨e,rfl,rfl⟩ := a.same x
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
      obtain ⟨rfl,rfl,rfl⟩ := b.same y
      obtain ⟨rfl,rfl⟩ := c.same z
      exact ⟨rfl,rfl,rfl⟩


def rate (k : ℕ) := 110000 + (Seed.budget k+3)

theorem sum_le {a b c i j x y z e l u : ℕ}
    (s : b ≤ a) (n : c ≤ b) (d : l ≤ a) (f : u ≤ b)
    (t : i ≤ 55000*(a+1)*(b+1)) (o : j ≤ 44000*(b+1)^2)
    (p : x ≤ e*c^2+13) (m : y ≤ 4+a*11) (w : z ≤ 60*(a+1)) :
    y+i+j+x+z+(2+5*(l+1))+(2+5*l)+(2+5*l)+(2+5*u)+31 ≤
      (110000+(e+3))*(a+1)*(b+1) := by
  have q : (b+1)^2 ≤ (a+1)*(b+1) := by rw [sq];gcongr
  have r : c^2 ≤ (a+1)*(b+1) := le_trans (by gcongr;omega) q
  nlinarith [Nat.mul_le_mul_left e r]



end
end FastLDMI.Dune
