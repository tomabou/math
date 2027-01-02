import NR53.TwigStamp
import NR53.SilentCostBoss
import NR53.SilentSheetRoll
import NR53.RecallSave

/-! Read the original header and its inverse order statistic directly from the physical scan. -/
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

def headerAt (z : Surface F) (i : ℕ) :=
  Reserve.card (asOffice (picture z) z.2.1.2) z.1.1.2 i

def traceAt (z : Surface F) (i : ℕ) := backOn z.2.1.2.1 (headerAt z i).2.1
def branchAt (z : Surface F) (i : ℕ) := z.2.1.1.2.1 i
def broadAt (z : Surface F) (i : ℕ) := (inspect z i).1.1.2.2

theorem paid_headerAt (a : Paid F r S T) (j : Paid F r J T)
    (e : ∀ i, (queryRate (S i):ℝ) ≤ T i) :
    Paid F r (fun i => headerAt (S i) (J i)) T := by
  let B := fun i => picture (S i)
  have b : Paid F r (fun i => dropGrid (B i)) T := by
    have u := Fixed.var (F:=F) (X:=Front.Data F)
    exact a.snd.fst.fst.thenFixed (u.fst.pair
      (u.snd.fst.pair ((Fixed.lit 0).empty.empty.pair u.snd.snd.snd))) (query_budget e)
  exact Splice.paid_card (B:=B) b a.snd.fst.snd a.fst.fst.snd j
    (fun i => le_trans (Nat.cast_le.mpr (by unfold queryRate;omega)) (e i))
    (fun i => le_trans (Nat.cast_le.mpr (by unfold queryRate;omega)) (e i))

theorem paid_traceAt (a : Paid F r S T) (j : Paid F r J T)
    (e : ∀ i, (queryRate (S i):ℝ) ≤ T i) :
    Paid F r (fun i => traceAt (S i) (J i)) T :=
  Splice.paid_back a.snd.fst.snd.fst (paid_headerAt a j e).snd.fst
    (fun i => le_trans (Nat.cast_le.mpr (by unfold queryRate;omega)) (e i))

theorem paid_branchAt (a : Paid F r S T) (j : Paid F r J T) (h : Budget T) :
    Paid F r (fun i => branchAt (S i) (J i)) T :=
  (a.snd.fst.fst.snd.fst.pair j).thenFixed (Fixed.left.get Fixed.right) h

end NR53.Reserve.Strand
