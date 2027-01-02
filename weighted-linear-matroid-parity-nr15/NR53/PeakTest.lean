import NR53.TwigReader
import NR53.BundleKeyPaid

/-! Recognize non-primary saved candidates with scalar tests, using only one local header and the saved code. -/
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

variable {M : I → Splice.Manual F} {V₀ : I → Mem Recall.Label} {A₀ : I → Reserve.Header}
  {W₀ : I → Bool}

def rivalTest (i key : ℕ) (v : Front.Card F) (h : Reserve.Header) (a : ℕ) :=
  !v.1.2.2 && !decide (v.1.2.1 = 0) && !decide (i = key) && !decide (h.1 = i) &&
    !decide (a = 0)

def rival (d : Drawer F) (i : ℕ) :=
  rivalTest i (branchAt d.1 i) (inspect d.1 i).1 (headerAt d.1 i) (savedAt d i)

def race (d : Drawer F) (l : ℕ) :=
  ByKey.winners (branchAt d.1) (rival d) (score d.1 d.2.1) (fun i => i+1) l

def choosePin (d : Drawer F) (w : Mem ℕ) (k : ℕ) :=
  if broadAt d.1 k then k else if w k = 0 then (headerAt d.1 k).1 else w k-1

theorem fixed_rivalTest {i k a : X → ℕ} {v : X → Front.Card F} {h : X → Reserve.Header}
    (j : Fixed F i) (b : Fixed F k) (s : Fixed F v)
    (t : Fixed F h) (e : Fixed F a) :
    Fixed F (fun x => rivalTest (i x) (k x) (v x) (h x) (a x)) :=
  (((s.fst.snd.snd.neg.both (s.fst.snd.fst.eq (.num 0)).neg).both (j.eq b).neg).both
    (t.fst.eq j).neg).both (e.eq (.num 0)).neg

theorem paid_rival {d : I → Drawer F} (a : Paid F r d T) (j : Paid F r J T)
    (e : ∀ i, (queryRate (d i).1:ℝ) ≤ T i) :
    Paid F r (fun i => rival (d i) (J i)) T := by
  have u := query_budget e
  have b := paid_branchAt a.fst j u
  have v := paid_inspect a.fst j e
  have l := paid_headerAt a.fst j e
  exact ((j.pair b).pair (v.fst.pair (l.pair (paid_savedAt a j e)))).thenFixed
    (fixed_rivalTest Fixed.left.fst Fixed.left.snd Fixed.right.fst Fixed.right.snd.fst
      Fixed.right.snd.snd) u

end NR53.Reserve.Strand
