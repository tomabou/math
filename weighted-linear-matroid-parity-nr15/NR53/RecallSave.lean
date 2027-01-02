import NR53.RecallMerge
import NR53.RecallTable

/-! Keep the scalar code only at the old maximum and possible higher-priority insertion hits. Entries at other coordinates will never be used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Recall
open Finset Matrix Skew Skew.Hubs Skew.Hubs.Delayed Skew.Hubs.Guide Classical
variable {F X : Type} [Field F] [DecidableEq F] {J : Type*} {T : J → ℝ}
  {n m k i j s t l : ℕ}

open Front
def resolve (c : Config F) (r : RankMap) (p : Mem ℕ) (back : Mem ℕ)
    (a : Mem Label) (i : ℕ) (h : Header) :=
  if wideAt c.1 i || decide (h.1 = i) then sooner (mainLabel c.2.2.1 h.2.1 back) (a i)
  else if p h.1 < p i then limit (r.2.1 (c.1.1.2.1 i)+2) (a i) else none

def answerAt (c : Config F) (r : RankMap) (p : Mem ℕ) (z : Office F) (a : Mem Label) (i : ℕ) :=
  resolve c r p z.1.2.1 a i (card z c.2.2.2 i)

def save (c : Config F) (r : RankMap) (p : Mem ℕ) (z : Office F) :=
  let a := table c r c.2.2.1
  tab 0 c.2.2.1 (fun i => (answerAt c r p z a i).2)

variable {c : X → Config F} {r : X → RankMap} {p b : X → Mem ℕ} {t₀ n₀ i₀ : X → ℕ}
  {a : X → Mem Label} {u : X → Header}

theorem fixed_mainLabel (m : Fixed F n₀) (t : Fixed F t₀) (v : Fixed F b) :
    Fixed F (fun x => mainLabel (n₀ x) (t₀ x) (b x)) := by
  have j := ((m.inc (.num 1)).times t).inc m
  exact .by_test (t.eq (.num 1)) ((Fixed.num 1).pair (.num 1))
    ((((Fixed.num 2).times j).inc (.num 2)).pair (((v.get t).dec (.num 1)).inc (.num 2)))

theorem fixed_resolve (m : Fixed F c) (v : Fixed F r) (q : Fixed F p) (y : Fixed F b)
    (d : Fixed F a) (i : Fixed F i₀) (h : Fixed F u) :
    Fixed F (fun x => resolve (c x) (r x) (p x) (b x) (a x) (i₀ x) (u x)) := by
  have j := (v.snd.fst.get (m.fst.fst.snd.fst.get i)).inc (.num 2)
  have t := d.get i
  exact ((wide_at_cost m.fst i).either (h.fst.eq i)).branch
    (fixed_sooner (fixed_mainLabel m.snd.snd.fst h.snd.fst y) t)
    (.by_test ((q.get h.fst).lt (q.get i)) (.by_test (t.fst.lt j) t fixed_none) fixed_none)

end NR53.Reserve.Recall
