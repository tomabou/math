import NR53.BasisJobs
import NR53.Toggle

/-! Recover every real tip from the two pair enumerations. The original numbering stays unchanged when a pair moves between lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Ordinary
open Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {m : ℕ} {s : State F} {u v : Mem ℤ}

def pairTips (s : State F) :=
  let a := roster s
  tab 0 s.1.pairs (fun j => 2 * Reprice.location s.2.1 a (backIds a) j)

omit [Field F] [DecidableEq F] in
theorem Order.pair_tip (o : Order (s.1.decode s.2.1) (singles s) (roster s))
    (i : Fin s.1.pairs) :
    pairTips s i.val = (o.place (realName i false)).val := by
  have l : Reprice.location s.2.1 (roster s) (backIds (roster s)) i.val =
      o.number (.inl i) := by
    by_cases h : i ∈ s.1.decode s.2.1
    · have t : s.2.1 i.val = true := (mem_filter.mp h).2
      rw [Reprice.location,ite_eq_left t,Order.number,dite_eq_left h]
      exact invIds_at o.pairs o.atPair ⟨i,h⟩
    · have t : s.2.1 i.val ≠ true := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
      rw [Reprice.location,ite_eq_right t,Order.number,dite_eq_right h]
      exact congrArg _ (invIds_at o.free o.atFree ⟨i,mem_compl.mpr h⟩)
  unfold pairTips
  rw [tab_in _ _ i.isLt,l]
  rfl

theorem paid_pairTips (x : I → State F) (y : ∀ i, Valid (x i))
    (h : Budget T) (r : ∀ i, ((x i).1.rows:ℝ) ≤ T i)
    (p : ∀ i, ((x i).1.pairs:ℝ) ≤ T i) :
    Paid F x (fun i => pairTips (x i)) T := by
  let A := State F × Roster × MapBack
  have w := Fixed.var (F := F) (X := A)
  have t := Fixed.var (F := F) (X := A × ℕ)
  have o := t.fst.snd.fst
  have b := t.fst.snd.snd
  have z := (t.fst.fst.snd.fst.get t.snd).branch (b.fst.get t.snd)
    ((o.fst.fst.inc o.snd.fst.fst).inc (b.snd.snd.get t.snd))
  have a := Paid.input.pair ((paid_roster x h r p).pair (paid_back x y h r p))
  exact a.seq (w.fst.fst.fst.snd.payTab (.num 0) ((Fixed.num 2).times z) _ h p)

end NR53.Ordinary
