import Rank2.CheckRank.Rank
import Rank2.Priority.Order

/-! A field-independent postcondition for program synthesis. It refers only
to the input addresses of the given size and to a proposed finite report.
Expansion cost is borne entirely by the generator, outside the tree. -/
set_option autoImplicit false
namespace Rank2.Synth
open CheckRank

def post (n p m : ℕ) (full : Bool) (y : Audit.Report n p m) : Fml :=
  .and (equal n p m y.1.val (Support.all m))
    (if full then .and (equal n p m y.1.val y.2)
      (conj (List.finRange m) fun i =>
        if y.2 i then smaller n p m y.1.val (Support.front y.2 i) else .yes)
    else .yes)

theorem post_iff {K : Type} [Field K] [DecidableEq K] (x : ℕ → K)
    (n p m : ℕ) (full : Bool) (y : Audit.Report n p m) :
    (post n p m full y).holds x ↔
      (let a := table n p m x
       y.1.val = Pencil.rank a (Support.all m) ∧
       (full = true → Pencil.Optimal a y.2 ∧ Pencil.Witness a y.1.val y.2 ∧ Pencil.First a y.2)) := by
  let a := table n p m x
  have deleted :
      (conj (List.finRange m) (fun i =>
        if y.2 i then smaller n p m y.1.val (Support.front y.2 i) else .yes)).holds x ↔
      ∀ i, y.2 i = true → Pencil.rank a (Support.front y.2 i) < y.1.val := by
    rw [holds_conj]
    apply forall_congr'
    intro i
    cases hi : y.2 i <;> simp [List.mem_finRange, holds_smaller, a]
  cases full with
  | false => simp [post, holds_equal]
  | true =>
    simp only [post, Fml.holds_and, holds_equal, ↓reduceIte, deleted, forall_const]
    constructor
    · rintro ⟨h, hs, hd⟩
      have opt : Pencil.First a y.2 := ⟨hs.symm.trans h, h ▸ hd⟩
      exact ⟨h, opt.optimal, h.symm ▸ opt.optimal.witness, opt⟩
    · rintro ⟨h, _, _, opt⟩
      exact ⟨h, h.trans opt.1.symm, h.symm ▸ opt.2⟩

end Rank2.Synth
