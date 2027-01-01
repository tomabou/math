import FastLDMI.Window.Charge.Bank

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree.Match Arms.Dag MM Blocking.Emit Star Scan Polar Polar.Port Arbor
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {t : Finset V} {x y : Store V K} {D E : Data V K}
  {f : V → K} {z : Trace V} {w l : List V}

def showTest (D E : Data V K) (z : Trace V) (f : V → K) (i : V) :=
  let R := z.roster E f (fun _ => ∅)
  duplicate D.hub D.B (R.read i) (R.border D (z.via i))

namespace Bank.Serves
variable {b e : Bank V K} (g : b.Serves D κ) (u : e.Serves E κ)
include g u

theorem port (z : Trace V) (f : V → K) (i : V) (p : Bool) (j : V) :
    let R := z.roster E f (fun _ => ∅)
    (b.terminal e z f i p j).value = target (R.read i) (R.border D (z.via i)) p j ∧
      (b.terminal e z f i p j).cost ≤ κ+30 := by
  cases p with
  | false =>
    simp [terminal,sample,target,Trace.roster,Trace.read,u.hub,steps]
  | true =>
    cases h : z.via i with
    | none => simp [terminal,previous,target,Trace.roster,Roster.border,h,g.source,steps]
    | some k =>
      have c := u.cost k j
      simp [terminal,previous,target,Trace.roster,Roster.border,h,u.value,Trace.edge,steps];omega

theorem reads (z : Trace V) (f : V → K) (i : V) :
    Bill.Reads (b.fetch e z f i) (showTest D E z f i) (κ+50) := by
  constructor
  · rintro (p|a) (q|y)
    · rfl
    · rw [fetch,showTest,duplicate,← g.hub]
      exact (g.port u z f i p _).1
    · rw [fetch,showTest,duplicate,← g.hub]
      exact congrArg Neg.neg (g.port u z f i q _).1
    simp [fetch,showTest,duplicate,g.hub,g.value]
  rintro (p|a) (q|y)
  · exact le_trans (show 5 ≤ 50 by decide) (Nat.le_add_left _ _)
  · exact Nat.add_le_add (b := κ+30) (d := 20) (g.port u z f i p _).2 (show 19 ≤ 20 by decide)
  · exact Nat.add_le_add_right (g.port u z f i q _).2 _
  exact Nat.add_le_add (g.cost _ _) (show 22 ≤ 50 by decide)

end Bank.Serves

end
end FastLDMI.Gliding
