import FastLDMI.Blocking.Pipe.Scalar.ReplayRun

/-! The extra scan time of actual replay is charged only to committed decreases, independently of the failed speculative probes. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {x₀ x₁ x₂ : Pulse n} {χ θ δ₀ : CursorMap n} {L : Finset (Fin n)}

theorem mark_time {choice : Option (Fin n)} : (mark x₀ D θ u choice).cost ≤ 15 := by
  cases choice with
  | some _ => simp only [mark];scalar_charges
  | none => simp only [mark];split <;> simp only <;> scalar_charges

theorem ballot_time (g : A.shallow r) :
    (ballot A L D θ u x₀).cost + unitPrice r*volume univ (ballot A L D θ u x₀).value.pos ≤
      (100+unitPrice r) + unitPrice r*volume univ x₀.pos := by
  let t := seek A x₀.live u 0 (x₀.pos u) 0
  have e : t.cost + unitPrice r*t.value.pos ≤ unitPrice r+unitPrice r*x₀.pos u :=
    seek_time g
  have q := mark_time (x₀:=x₀) (D:=D) (θ:=θ) (u:=u) (choice:=t.value.dest)
  have b := congrArg (unitPrice r * ·) (vol_change x₀.pos u t.value.pos)
  simp only [mul_add] at b
  unfold t at e q b
  unfold ballot
  split
  · simp only [record];scalar_charges
  · simp only;scalar_charges

theorem replay_time (g : A.shallow r) :
    (replay A L D θ x₀).cost + unitPrice r*volume univ (replay A L D θ x₀).value.pos ≤
      spanCost r n + unitPrice r*volume univ x₀.pos := by
  have t := stride_bill (step:=ballot A L D θ) (Φ:=fun y => unitPrice r*volume univ y.pos)
    (fun i v => ballot_time g) (lane n true).value x₀
  rw [lane_length] at t
  simp only [replay,lane_time,copyPulse_eq,spanCost,mul_add,mul_one,add_mul] at t ⊢
  scalar_charges

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
