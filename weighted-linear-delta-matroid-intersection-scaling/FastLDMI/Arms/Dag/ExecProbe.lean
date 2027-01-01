import FastLDMI.Arms.Dag.Timed

/-! # Costed execution for a pair of permanent positions -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {s t w r A L J R : Finset I} {i j k a b c : I} {φ ψ : I → I}
    {M : I → Symbol I K} {P Q : Script I K}
    {x y : Symbol I K} {o : Order I} {n : ℕ}

def directCharge (K : Type) [Field K] [DecidableEq K] (o : Order I) :=
  charge (K := K) o [.check,.check,.done]

def specialCharge (K : Type) [Field K] [DecidableEq K] (o : Order I)
    (L : Finset I) (i : I) :=
  charge (K := K) o [.check,.check,.retire L i,.simple,.done]

inductive ExecProbe (o : Order I) (M : I → Symbol I K) (A L : Finset I) (φ : I → I)
    (i j : I) : Finset I → (I → I) → Script I K → ℕ → Prop
  | gone : (i ∉ L ∨ j ∉ L) → ExecProbe o M A L φ i j L φ .empty (directCharge K o)
  | none : i ∈ L → j ∈ L → i ∉ A → j ∉ A →
      ExecProbe o M A L φ i j L φ .empty (directCharge K o)
  | left : i ∈ L → i ∉ A → j ∈ A →
      ExecProbe o M A L φ i j (L.erase i) φ (.lift A (M j) (.say (M i).e)) (specialCharge K o L i)
  | right : j ∈ L → j ∉ A → i ∈ A →
      ExecProbe o M A L φ i j (L.erase j) φ (.lift A (M i) (.say (M j).e)) (specialCharge K o L j)
  | same : i ∈ A → j ∈ A → φ i = φ j →
      ExecProbe o M A L φ i j L φ .empty (directCharge K o)
  | merge {g a h b J w k P n} : i ∈ A → j ∈ A → φ i ≠ φ j →
      Arrange (color A φ (φ i)) (φ i) (color A φ (φ j)) (φ j) g a h b →
      ExecDuel o M A φ L g a (M a) h b J w k P n →
      ExecProbe o M A L φ i j J (repaint φ w k) (restoreBoth M A φ i j P)
        (charge (K := K) o [.check,.check,.choice A φ i,.choice A φ j,.sort,.enter,
          .recolor φ w k,.markTwo,.done]+n)

theorem Probe.run (v : Probe M A L φ i j J ψ P) (o : Order I) :
    ∃ n, ExecProbe o M A L φ i j J ψ P n := by
  cases v with
  | gone m => exact ⟨_,.gone m⟩
  | none a b c d => exact ⟨_,.none a b c d⟩
  | left a b c => exact ⟨_,.left a b c⟩
  | right a b c => exact ⟨_,.right a b c⟩
  | same a b c => exact ⟨_,.same a b c⟩
  | merge a b c d e =>
    obtain ⟨_,w⟩ := e.run o
    exact ⟨_,.merge a b c d w⟩

theorem ExecProbe.read (v : ExecProbe o M A L φ i j J ψ P n) :
    Probe M A L φ i j J ψ P := by
  cases v with
  | gone m => exact .gone m
  | none a b c d => exact .none a b c d
  | left a b c => exact .left a b c
  | right a b c => exact .right a b c
  | same a b c => exact .same a b c
  | merge a b c d e => exact .merge a b c d e.read

theorem ExecProbe.bound (v : ExecProbe o M A L φ i j J ψ P n) :
    n ≤ fee o * P.size * 2 := by
  cases v with
  | gone | none | left | right | same =>
    exact (charge_le _ _ (by simp)).trans
      ((Nat.le_mul_of_pos_right _ (Script.pos _)).trans (Nat.le_mul_of_pos_right _ (by decide)))
  | merge _ _ _ _ v =>
    refine (Nat.add_le_add (charge_le _ _ (by simp)) v.bound).trans ?_
    simp only [restoreBoth,Script.size,Nat.mul_add,Nat.mul_one]
    omega

end FastLDMI.Arms.Dag
