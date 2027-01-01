import FastLDMI.Window.Relay.Pin

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Relay
variable {b : V → Bool} {v : Index V} {r₀ : Option V → ℕ}
variable {J : Dates V} {e₁ : Bank V K}

variable {D₁ : Data V K}

theorem Pin.masked (a : Pin D s h) (v : s.Closed M) (l : ∀ i, g i < m)
    (r : z.rank = schedule s g m) (c : D₁.c = E.c) (b : D₁.c h = 0)
    (f : V → K) (T : V → Finset V) (n : ℕ) :
    inZone (z.roster E f T).rank n ((z.roster E f T).past D₁) (family D.hub h) =
      inZone (schedule s g m) n (Trace.row E) ((family D.hub h).erase h) := by
  have x : (z.roster E f T).rank = schedule s g m := by
    rw [← r]; funext a;cases a <;> rfl
  rw [x]
  have y (i : V) : z.on i ↔ 0 < s.stamp i := by
    change 0 < z.rank (some i) ↔ _
    rw [r,← (schedule_ok v l).live]; rfl
  ext ⟨i,j⟩
  by_cases u : i = h
  · subst i
    have t := (y h).mpr (a.key v)
    cases j <;> simp [inZone,Touch,Roster.past,Trace.roster,Trace.edge,b,t]
  have k : i ∈ (family D.hub h).erase h ↔ i ∈ family D.hub h := by simp [u]
  by_cases t : i ∈ family D.hub h
  · have n : ¬ z.on i := mt (y i).mp (a.dormant v i (k.mpr t))
    cases j <;> simp only [inZone,k,Touch,Roster.past,Trace.roster,Trace.edge,c,if_neg n,
      Trace.row]
  simp [inZone,k,t]

end Relay

end
end FastLDMI.Gliding
