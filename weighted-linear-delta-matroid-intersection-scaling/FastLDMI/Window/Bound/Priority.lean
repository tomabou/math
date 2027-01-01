import FastLDMI.Window.Bound.Charge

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

namespace Bound
open Cost
variable {X : Sheet V K} {E₁ : Data V K} {z₁ : Trace V} {w₁ : V → Record V} {q₁ : V → ℤ}

variable (a₀ : Before C z E D g w) (x₀ : Checkpoint C z E M q c p κ s t y w g keep X)
  (a₁ : After D t X g m q E₁ z₁ w₁ q₁)

/-!
# A comparison which can still be charged

The potential is a set of ordered pairs. Its first axis is an old
active. The second axis may itself be an active, or it may be a
passive which has yet to test that first axis.
-/

def Available (E : Data V K) (z : Trace V) (w : V → Record V) (i j : V) :=
  z.on j ∨ (j ∉ solid E z ∧ E.c j = 0 ∧ (w (E.hub j)).cut < z.stamp i)

def Credit (E : Data V K) (z : Trace V) (w : V → Record V) (q : V → ℤ) (i j : V) :=
  z.on i ∧ (0 < q i + q j ∨ (q i + q j = 0 ∧ Available E z w i j))

def Delayed (D : Data V K) (s : State V K) (q : V → ℤ) (cut : V → ℕ) (i j : V) :=
  s.mode j = .off ∧ ¬ (cut j < 1 ∧ D.c j ≠ 0) ∧ cut j < s.stamp i ∧ q j = - q i

def light (D : Data V K) (keep : V → Bool) : Finset V :=
  univ.filter fun j => keep (D.hub j) = false

def Main (E : Data V K) := ∀ j, E.c j ≠ 0 → E.hub j = j

include a₀ x₀

theorem cutoff (v : i ∈ fixed C z E s) (l : j ∉ light D keep)
    (k : z.stamp i ≤ (w (E.hub j)).cut) :
    s.stamp i ≤ headCut C y keep w j := by
  obtain ⟨_,_,_,e⟩ := x₀.prior
  have r : keep (D.hub j) = true := by simpa [light] using l
  have p : 0 < (w (E.hub j)).cut := lt_of_lt_of_le (mem_fixed.mp v).1 k
  have a := (e.point_kept a₀.archive r (e.book.outward j).symm p).2
  have z := carry x₀ v
  rw [headCut,Function.comp_apply,e.book.now.hub]
  apply (a (some i) z.2.1).mpr
  change y.marks.slot i ≤ _
  rw [z.2.2]
  exact k

theorem quiet (o : Main E) (d : Delayed D s q (headCut C y keep w) i j) :
    E.c j = 0 := by
  by_contra a
  obtain ⟨_,_,_,e⟩ := x₀.prior
  apply d.2.1
  refine ⟨?_,by rwa [e.book.opens.source]⟩
  rw [headCut,Function.comp_apply,e.book.now.hub,keepCut,e.book.past.hub,
    e.book.outward,o _ a]
  have v : ¬ 0 < (w j).cut := fun h => a (e.book.opens.source ▸
    (a₀.archive j (o _ a) h).2.1)
  rw [if_neg (fun m => v m.2)]
  exact Nat.zero_lt_one

end Bound

end
end FastLDMI.Gliding
