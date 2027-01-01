import FastLDMI.Reef.Response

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

variable {a₀ : Cell E I K} {X Y : E → K} {q₀ : Label I K} {t₀ : Finset I}


theorem GoodOn.head (h : GoodOn f ((e,r)::w) X) : Good (f e) (X e) :=
  h _ _ (.head _)

theorem GoodOn.tail (h : GoodOn f ((e,r)::w) X) : GoodOn f w X :=
  fun _ _ m => h _ _ (.tail _ m)

namespace Log

theorem quiet (h : Log C A p k d f s w z n)
    (r : Wave.Printed C A k s ρ) (b : GoodOn f w X)
    (j : Hush (score k ρ X) (deck true w)) :
    Wave.Printed C A k z ρ ∧ Hush (score k ρ X) (deck false w) := by
  induction h with
  | nil => exact ⟨r,hush_nil⟩
  | cons i g ih =>
    cases i with
    | made q =>
      rw [deck_cons,hush_append,hush_record] at j ⊢
      have m := (q.quiet r.2 b.head).mp j.1
      obtain ⟨u,y⟩ := ih (q.forward r b.head j.1) b.tail j.2
      exact ⟨u,Script.quiet.mpr m,y⟩

theorem lead (h : Log C A p k d f s w z n)
    (r : Wave.Printed C A k s ρ) (b : GoodOn f w X)
    (j : First (score k ρ X) a₀ (deck true w)) :
    First (score k ρ X) a₀ (deck false w) := by
  induction h with
  | nil => simpa [deck] using j.mem
  | cons i g ih =>
    cases i with
    | made q =>
      rw [deck_cons,First.append,first_record,hush_record] at j ⊢
      rcases j with ⟨m,j,l⟩|⟨u,t⟩
      · exact .inl ⟨m,j,q.first r.2 b.head l⟩
      exact .inr ⟨Script.quiet.mpr ((q.quiet r.2 b.head).mp u),
        ih (q.forward r b.head u) b.tail t⟩

theorem sub (h : Log C A p k d f s w z n) :
    (deck true w).Sublist (deck false w) := by
  induction h with
  | nil => exact .slnil
  | cons i _ ih => exact List.Sublist.append (i.budget.2.2.1.map _) ih

end Log


end
end FastLDMI.Reef
