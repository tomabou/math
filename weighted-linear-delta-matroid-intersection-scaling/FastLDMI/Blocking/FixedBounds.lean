import FastLDMI.Blocking.FixedCharge
import FastLDMI.Blocking.FixedSearch
import FastLDMI.Blocking.FixedNext

/-! Total correctness and the aggregate charge of the recursive loop. -/

set_option linter.unusedSectionVars false
namespace FastLDMI.Blocking.Fixed
open LDMI HI Finset MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]
    {M : LDMI.Mat (Axes T I) K} {live t u : Finset T} {s q : Finset I}
    {tt : Axis T} {ii : Axis I} {z : Schedule T I (HI.Code.Bank I)}
    {g : Kernels} {ε X Y C D : ℝ} {cap n : ℕ}

open Phase

variable {a : Move T I} {z' : Result (Answer T I)}

theorem bounds_some (h : Realizes g ε X Y C D) (hM : Alt M)
    (ha : Good M live cap a)
    {x : ℕ} (hx : (x:ℝ) ≤ scanRate Y ε * ((Nat.sqrt a.p.gains:ℝ) * base (width T I) ε))
    (tail : Bounds (advanceState g tt ii M live a).value.1
      (advanceState g tt ii M live a).value.2 (cap-a.p.gains) ε Y C D z') :
    Bounds M live cap ε Y C D
      ⟨(append tt ii a z'.value).value,
        x + (advanceState g tt ii M live a).cost + z'.cost + (append tt ii a z'.value).cost + 9⟩ := by
  obtain ⟨ps, ht, hc⟩ := tail
  obtain ⟨hB, hl, hstep, b, y, hcost, hb, hy⟩ := advance_spec tt ii h hM ha
  obtain ⟨hp, hr⟩ := append_spec tt ii a z'.value
  rw [hl] at ht
  refine ⟨a.p::ps, ?_, ?_⟩
  · rw [hp]
    exact trace_cons hM ha hstep ht
  · rw [budget_cons]
    have hn := width_pos (T:=T) (I:=I)
    have hb' : b + (append tt ii a z'.value).cost + 9 ≤ 1000 * width T I := by omega
    have h' := success_charge h hn (sqrt_pos ha.positive) hb' hx hy
    push_cast at h' ⊢
    have hcost' : ((advanceState g tt ii M live a).cost:ℝ) = b+(y:ℝ) := by exact_mod_cast hcost
    linarith only [h', hcost', hc]

theorem loop_bounds (h : Realizes g ε X Y C D) (tt : Axis T) (ii : Axis I)
    (hM : Alt M) (live : Finset T) {fuel : ℕ} (enough : cap ≤ fuel) :
    Bounds M live cap ε Y C D (loop g tt ii fuel M live cap) := by
  induction fuel generalizing M live cap with
  | zero =>
    obtain rfl : cap = 0 := by omega
    rw [loop]
    exact bounds_zero h hM (by decide)
  | succ fuel ih =>
    rw [loop]
    split
    · subst cap
      exact bounds_zero h hM (by decide)
    · rename_i hcap
      dsimp only
      obtain ⟨hsearch,hcost⟩ := search_spec tt ii h hM live (Nat.pos_of_ne_zero hcap)
      cases hit : (search g tt ii M live cap).value with
      | none =>
        rw [hit] at hsearch hcost
        cases hsearch with
        | none stop =>
          simp only [factor, Nat.cast_one, one_mul] at hcost
          exact bounds_nil h hM (fun _ => stop) (it:=3) le_rfl hcost
      | some a =>
        rw [hit] at hsearch hcost
        cases hsearch with
        | some ha =>
          have hB := (advance_spec tt ii h hM ha).1
          have hpos := ha.positive
          have hf : cap-a.p.gains ≤ fuel := by omega
          exact bounds_some h hM ha hcost (ih hB _ hf)

theorem solve_bounds (h : Realizes g ε X Y C D) (tt : Axis T) (ii : Axis I)
    (hM : Alt M) (live : Finset T) (cap : ℕ) :
    Bounds M live cap ε Y C D (solve g tt ii M live cap) :=
  loop_bounds h tt ii hM live le_rfl

end
end FastLDMI.Blocking.Fixed
