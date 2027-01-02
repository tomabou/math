import NR53.TwigStamp
import NR53.SilentSheetRoll
import NR53.SilentSignalPriority
import NR53.RecallSave

/-! A parent decision uses one earlier tag, one threshold and two individual priority reads. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand

variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}

open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}

def score (z : Surface F) (m : Manual F) :=
  priorityAt m.1.2.1 z.2.1.1 m.2.2

def decideParent (n i : ℕ) (h : Reserve.Header) (wide : Bool) (small big tick back : ℕ)
    (lab : Recall.Label) :=
  if wide || decide (h.1 = i) then
    Recall.sooner (Recall.mainLabel n h.2.1 (fun _ => back)) lab
  else if small < big then Recall.limit (tick+2) lab else Recall.none

theorem fixed_decideParent {n i small big tick back : X → ℕ}
    {h : X → Reserve.Header} {wide : X → Bool} {lab : X → Recall.Label}
    (a : Fixed F n) (b : Fixed F i) (c : Fixed F h) (d : Fixed F wide)
    (u : Fixed F small) (v : Fixed F big) (g : Fixed F tick) (m : Fixed F back)
    (z : Fixed F lab) :
    Fixed F (fun x => decideParent (n x) (i x) (h x) (wide x) (small x) (big x)
      (tick x) (back x) (lab x)) :=
  (d.either (c.fst.eq b)).branch
    (Recall.fixed_sooner (Recall.fixed_mainLabel a c.snd.fst m.empty) z)
    (.by_test (u.lt v) (.by_test (z.fst.lt (g.inc (.num 2))) z Recall.fixed_none)
      Recall.fixed_none)

theorem paid_score {M : I → Manual F} (a : Paid F r S T) (b : Paid F r M T)
    (j : Paid F r J T) (h : Budget T) :
    Paid F r (fun i => score (S i) (M i) (J i)) T :=
  ((b.fst.snd.fst.pair a.snd.fst.fst).pair (b.snd.snd.pair j)).thenFixed
    (Splice.fixed_priority Fixed.left.fst Fixed.left.snd Fixed.right.fst Fixed.right.snd) h

end NR53.Reserve.Strand
