import UTinyNetwork
import UTinyBounds

/-!
Three booleans suffice for the search on a pair: whether it was nonzero
at the old centre, whether it is nonzero at a regular new centre, and
whether its required preservation tests pass.
-/
set_option autoImplicit false
namespace SymbolicRank.Uniform

structure PairFlags where
  old : Bool
  edge : Bool
  keep : Bool

variable {I F : Type}

def Job.tinyFlags (q : Network I) (i j : I) (old : Bool) : Job PairFlags := do
  let edge ← tinyHnz q i j
  let inp ← tinyLive q false i
  let out ← tinyLive q true i
  pure ⟨old, edge, inp && out && (!old || edge)⟩

variable [Field F] [DecidableEq I] {p : Net I F} {x : I → F} {i j : I}

def PairFlags.Valid (flags : PairFlags) (p : Net I F) (x : I → F) (i j : I) :=
  (flags.old = true ↔ p.H i j ≠ 0) ∧
  (flags.edge = true ↔ p.EdgeTest i j x) ∧
  (flags.keep = true ↔ p.keepPair x i j)

theorem PairFlags.singular (fail : ¬ p.OK x) {b : Bool} (old : b = true ↔ p.H i j ≠ 0) :
    (PairFlags.mk b false false).Valid p x i j :=
  ⟨old,iff_of_false Bool.false_ne_true (fun h => fail h.1),
    iff_of_false Bool.false_ne_true (fun h => fail h.1)⟩

theorem PairFlags.regular (ok : p.OK x) {b edge inp out : Bool}
    (old : b = true ↔ p.H i j ≠ 0)
    (new : edge = true ↔ (p.move x).H i j ≠ 0)
    (hi : inp = true ↔ (p.move x).Live false i)
    (ho : out = true ↔ (p.move x).Live true i) :
    (PairFlags.mk b edge (inp && out && (!b || edge))).Valid p x i j := by
  refine ⟨old,by simp only [Net.EdgeTest,ok,true_and,new],?_⟩
  change (inp && out && (!b || edge)) = true ↔ _
  have ib : inp = true ↔ (p.move x).In i := hi
  have ob : out = true ↔ (p.move x).Out i := ho
  have nb : (!b) = true ↔ ¬ (p.H i j ≠ 0) := by rw [← old]; cases b <;> decide
  simp only [Bool.and_eq_true,Bool.or_eq_true,nb,ib,ob,new,Net.keepPair,ok,true_and,
    and_assoc,or_iff_not_imp_left,not_not]

theorem PairFlags.Valid.of_cut [Fintype I] {T : I → Prop} [Fintype (Subtype T)]
    {f : PairFlags} (on : On T x) (i j : Subtype T)
    (h : f.Valid (p.cut T) (fun k => x k.val) i j) :
    f.Valid p x i.val j.val := by
  exact ⟨by simpa only [Net.cut_H] using h.1,
    h.2.1.trans (p.cut_EdgeTest on i j).symm,h.2.2.trans (p.cut_keepPair on i j).symm⟩

theorem Checks.tinyFlags [DecidableEq F] [Height F]
    {s : Tape F} {q : Network I} {B : ℕ} {old : Bool}
    (ok : p.OK x) (known : old = true ↔ p.H i j ≠ 0)
    (hq : s.Net q (p.move x) B) :
    Checks s (Job.tinyFlags q i j old) 74 (10*B+9) (fun _ f => f.Valid p x i j) := by
  unfold Job.tinyFlags
  refine (tinyHnz hq i j).bind' (d := 16) le_rfl le_rfl ?_
  intro t h _ e
  refine (tinyLive (hq.use h) false i _).bind' (d := 8) le_rfl le_rfl ?_
  intro u k _ inp
  refine (tinyLive (hq.use (h.trans k)) true i _).bind' (d := 0) le_rfl le_rfl ?_
  intro _ _ _ out
  exact .done (PairFlags.regular ok known e inp out)

end SymbolicRank.Uniform
