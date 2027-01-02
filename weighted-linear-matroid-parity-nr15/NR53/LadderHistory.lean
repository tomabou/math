import NR53.LadderStops
import NR53.DelayedChronology

/-! Every earlier cut can be recovered as an unchanged prefix of the final book with the same timestamps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}

namespace Stops
variable {w} (d : w.Stops ρ Z N u b)
include d

theorem earlier (a : m ≤ N) :
    ∃ v l t, w.Stops ρ Z m v l ∧
      Delayed.Chain w.afterHubs Set.univ w.fixedOld v u t ∧ b = l+t := by
  induction d with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero a
    exact ⟨_,_,_,.zero,.nil,rfl⟩
  | @next N b t u v e c h ih =>
    rcases a.eq_or_lt with rfl|a
    · exact ⟨_,_,_,e.next c h,.nil,rfl⟩
    obtain ⟨v',l,t',p,q,d⟩ := ih (Nat.le_of_lt_succ a)
    exact ⟨_,_,_,p,q.trans (c.mono (Set.subset_univ _)),by omega⟩

end Stops

theorem chain_extends (d : Delayed.Chain w.afterHubs L w.fixedOld u v t)
    (f : Fresh u.L u.order u.next) : Extends u.L v.L v.order :=
  fun _ h => ⟨(d.kept h).1,(d.kept h).2.1,fun _ e t => d.prior f h e t⟩

theorem final_chain (d : w.Entire ρ Z N u v b t) :
    Delayed.Chain w.afterHubs Set.univ w.fixedOld (Delayed.Desk.init w.afterHubs) v (b+t) :=
  d.stops.chain.trans d.rest

end Look
end NR53.Front
