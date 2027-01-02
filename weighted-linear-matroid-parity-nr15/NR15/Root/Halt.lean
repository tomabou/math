import NR15.Root.Weld

/-! A stopped search returns either a genuine cut or a proof of
absence of targets. The returned root id plus the disjoint-set
forest encodes the set even when addresses are sparse. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.World
open NR53 NR15.Run NR15.Run.Forest Finset Trail
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {k l u m : ℕ} {r : Mem ℕ}
  {w : World} {g : Report} {p q : Option I}

def test (w : World) : Bool :=
  if level w = 0 then decide ((todo w).1 ≠ 0)
  else if (cell w).1 = false then true
  else if goal w ≠ 0 then true
  else decide ((waiting w).1 ≠ 0)

def accept (w : World) (n : ℕ) : Bool :=
  if level w = 0 then false else decide (size w.1.1 (front w) ≠ n)

def Verdict (t : Trial K L) (e : I → ℕ) (w : World) (r : Mem ℕ) :=
  if accept w (names e).card then Proper L K (fib e r (front w))
  else ∀ S, ¬t.target S

theorem Valid.verdict (v : Valid t a e w r) (l : Links L a) (h : test w = false) :
    Verdict t e w r := by
  by_cases n : level w = 0
  · simp [test,n] at h
    simp only [Verdict,accept,ite_eq_left n,Bool.false_eq_true,ite_eq_right,not_false_eq_true]
    intro S z
    rcases v.seek _ z with ⟨j,b,_⟩ | ⟨b,_⟩ <;> omega
  have u : 0 < level w := Nat.pos_of_ne_zero n
  have q := v.trail.top u
  have m : (cell w).1 = true := by
    cases p : (cell w).1 <;> simp_all [test]
  have d : (waiting w).1 = 0 := by
    simp [test,n,m] at h
    exact h.2
  simp only [Verdict,accept,ite_eq_right n,decide_eq_true_eq]
  split
  next p => exact (v.here u).final l m d (fun e => p ((v.desk.size_eq q).mpr e))
  next p =>
    intro S z
    have y : fib e r (front w) = univ := by
      by_contra b
      exact p (fun f => b ((v.desk.size_eq q).mp f))
    obtain ⟨i,b⟩ := (t.proper z).1
    have f := (v.here u).tied S z i (y.symm ▸ mem_univ i) b
    rw [y] at f
    exact (t.proper z).2.1 (Subset.antisymm (subset_univ _) f)

theorem test_fixed : Fixed F test := by circuit

end NR15.Root.DNS.World
