import FastLDMI.Blocking.Pipe.Tier.ChordSettled

/-! # Restore a winning support or the absence of a winner -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}

open Numeric Numeric.Power
variable {δ : ℕ} {α β : Type} {R : Finset I} {xs : List I}

variable {w : Bins I} {P Q : Finset I} {p₀ : Plan I K} {q₀ : LayoutPlan I K}

open RestorePlan
variable [Fintype I]

variable {X : Type} [LinearOrder X] [Fintype X] {d₀ : Memo.Link X I K}
    {out : Ending D d₀} {b₀ : Lite.Chart D I K}


def pick (o : Arms.Dag.Order I) (δ : ℕ) (A : I → I → K)
    (t : ℕ → Option I) (w : Bins I) (b : Lite.Chart D I K) :
    Result (Option (Bid D I K × Finset I)) :=
  match b.selection with
  | none => ⟨none,fetch1 + readNode 0 + formNode 0 + produce 1⟩
  | some (bid,q) =>
    let z := invoke (clearCode K o.axis) ()
    let v := replay o δ A t w q z.value
    ⟨some (bid,v.value),fetch1 + readNode 1 + fields 2 + callWith 1 + z.cost +
      callWith 7 + v.cost + formNode 2 + formNode 1 + produce 1⟩

theorem pick_ok (o : Arms.Dag.Order I) (δ : ℕ) (d : Guide A S L)
    (y : Layout (L \ S) w) (z : Tracks b₀.board t)
    (s : b₀.Safe (L \ S)) (l : b₀.Selects (L \ S) w.color out.winner)
    (v : VerifiedPeriod A S L φ out) (e : w.color = out.colors) :
    ExactResult A S L out (pick o δ A t w b₀).value ∧
    (pick o δ A t w b₀).cost ≤
      300*b₀.size + 2000*(o.axis.len+1) + Fintype.card I*(220*(δ+1)) := by
  rcases l with ⟨u,q⟩|⟨h,a,u,q,r⟩
  · refine ⟨.inl ⟨q,by simp [pick,u]⟩,?_⟩
    simp only [pick,u];scalar_charges
  obtain ⟨P,n,r₀⟩ := v.award d q
  have h₁ := (v.won _ q).fits
  have p := e.symm ▸ v.final
  have valid := s.plan _ _ u
  have b := r₀.2
  rw [←e,settled (canonical p) r h₁] at b
  have empty : Sealed (fiber (L \ S) w.color) ∅ := by simp [Sealed]
  have result := replay_ok o δ d.upper p y z r valid h₁ empty b
  refine ⟨.inr ⟨h,P,n,r₀,?_⟩,?_⟩
  · simp only [pick,u,invoke_value,result]
  have t₀ := invoke_time (clearCode K o.axis) ()
  have t₁ := replay_cost o δ p y z r valid h₁ empty
  simp only [pick,u,invoke_value,Lite.Chart.size]
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
