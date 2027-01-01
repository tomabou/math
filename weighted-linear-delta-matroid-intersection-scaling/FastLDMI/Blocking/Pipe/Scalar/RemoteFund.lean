import FastLDMI.Blocking.Pipe.Scalar.TableCredit

/-! A new crossing only consumes the reserve of its own local cursor. The mandatory earlier-block sweep spends its actual remote credit decrease. -/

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

open Pointer
variable {N : ℕ}

namespace Inquiry

variable {ω₀ : Inquiry n N V W K}

variable {P : Finset (Fin n)}

theorem far_end (g : Available ω₀ t δ) (a : Answers ω₀ χ)
    (b : Stable A R χ (start P S p θ) x₁) :
    farMass ω₀.steps x₁.pos x₁.cross ≤ farMass ω₀.steps p θ := by
  unfold farMass volume
  refine sum_le_sum (fun i _ => ?_)
  by_cases d : i ∈ near P S p
  · have z := b.shift.close i d (by simp [b.done])
    have y := (mem_filter.mp d).2
    rw [stock,stock,if_neg y]
    split
    next h => rw [z.1 h];exact a.cap g i
    exact le_rfl
  obtain ⟨_,_,u,v⟩ := b.shift.same i d
  change p i = x₁.pos i at u
  change θ i = x₁.cross i at v
  rw [stock,stock,u,v]

theorem remote_time (g : Available ω₀ t δ) (a : Answers ω₀ χ)
    (s : n ≤ ω₀.steps*ω₀.table.group)
    (b : Stable A R χ (start P S p (ω₀.send (distant P S p) q).value) x₁) :
    (ω₀.send (distant P S p) q).cost*ω₀.table.group +
      376000*t*farMass ω₀.steps x₁.pos x₁.cross ≤
    376000*t*farMass ω₀.steps p q + 760000*(t*ω₀.steps)*ω₀.table.group := by
  let d := distant P S p
  have z := send_time g d q
  have h := far_change (q:=q) (p:=p) g (F:=d) (fun _ m => (mem_filter.mp m).2)
  have y := far_end g a b
  have r : d.card ≤ n := by simpa using card_le_univ d
  have e := Nat.mul_le_mul_left (376000*t) (r.trans s)
  have c := congrArg (376000*t * ·) h
  have l := Nat.mul_le_mul_left (376000*t) y
  unfold d at e z c
  simp only [mul_add] at z c
  rw [show 376700*t*(ω₀.steps*ω₀.table.group) =
       376700*(t*ω₀.steps)*ω₀.table.group by ring] at z
  rw [show 376000*t*(ω₀.steps*ω₀.table.group) =
       376000*(t*ω₀.steps)*ω₀.table.group by ring] at e
  ring_nf at e z c l ⊢
  omega

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
