import FastLDMI.TrailPass.Compare

/-! A charged call on two permanent positions, with no numerical time input. The pair is restored only after the duel. -/

namespace FastLDMI.TrailPass
open Arms.Dag
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {M : I → Symbol I K} {o : Order I} {A L J s t w : Finset I}
    {P : Script I K} {i j k : I} {x y : Symbol I K} {n : ℕ}
    {φ ψ : I → I} {r : List (Arms.Dag.Part I K)}

def simple : Parts I K := [.check,.check,.done]

def retire (L : Finset I) (i : I) : Parts I K :=
  [.check,.check,.retire L i,.simple,.done]

inductive ProbeLog (o : Order I) (M : I → Symbol I K) (A L : Finset I) (φ : I → I)
    (i j : I) : Finset I → (I → I) → Script I K → Parts I K → Prop
  | gone : (i ∉ L ∨ j ∉ L) → ProbeLog o M A L φ i j L φ .empty simple
  | none : i ∈ L → j ∈ L → i ∉ A → j ∉ A →
      ProbeLog o M A L φ i j L φ .empty simple
  | left : i ∈ L → i ∉ A → j ∈ A →
      ProbeLog o M A L φ i j (L.erase i) φ (.lift A (M j) (.say (M i).e)) (retire L i)
  | right : j ∈ L → j ∉ A → i ∈ A →
      ProbeLog o M A L φ i j (L.erase j) φ (.lift A (M i) (.say (M j).e)) (retire L j)
  | same : i ∈ A → j ∈ A → φ i = φ j →
      ProbeLog o M A L φ i j L φ .empty simple
  | merge {g a h b J w k P r} : i ∈ A → j ∈ A → φ i ≠ φ j →
      Arrange (color A φ (φ i)) (φ i) (color A φ (φ j)) (φ j) g a h b →
      DuelLog o M A φ L g a (M a) h b J w k P r →
      ProbeLog o M A L φ i j J (repaint φ w k) (restoreBoth M A φ i j P)
        (splice [.check,.check,.choice A φ i,.choice A φ j,.sort,.enter]
          [.recolor φ w k,.markTwo,.done] r)

theorem probe_cost (p : ProbeLog o M A L φ i j J ψ P r) :
    ExecProbe o M A L φ i j J ψ P (charge o r) := by
  cases p with
  | gone a => exact .gone a
  | none a b c d => exact .none a b c d
  | left a b c => exact .left a b c
  | right a b c => exact .right a b c
  | same a b c => exact .same a b c
  | merge a b c d u => rw [charge_splice]; exact .merge a b c d (duel_cost u)

theorem probe_run (p : ExecProbe o M A L φ i j J ψ P n) :
    ∃ r, ProbeLog o M A L φ i j J ψ P r ∧ charge o r = n := by
  cases p with
  | gone a => exact ⟨_,.gone a,rfl⟩
  | none a b c d => exact ⟨_,.none a b c d,rfl⟩
  | left a b c => exact ⟨_,.left a b c,rfl⟩
  | right a b c => exact ⟨_,.right a b c,rfl⟩
  | same a b c => exact ⟨_,.same a b c,rfl⟩
  | merge a b c d u =>
    obtain ⟨r,h,e⟩ := duel_run u
    refine ⟨_,.merge a b c d h,?_⟩
    rw [charge_splice,e]
    rfl

end
end FastLDMI.TrailPass
