import NR53.TwigOffice
import NR53.TwigDecide

/-! A complete saved-parent probe charges the header, inverse lookup, normalized direction and order threshold. -/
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

abbrev Drawer (F : Type) :=
  Surface F × Manual F × Cue.Pool × Mem Recall.Label

def answer (z : Surface F) (m : Manual F) (p : Cue.Pool) (a : Mem Recall.Label) (i : ℕ) :=
  decideParent (lengthOf z) i (headerAt z i) (broadAt z i) (score z m (headerAt z i).1)
    (score z m i) (stamp z p (branchAt z i)) (traceAt z i) (a i)

def savedAt (d : Drawer F) (i : ℕ) := (answer d.1 d.2.1 d.2.2.1 d.2.2.2 i).2

theorem paid_answer (a : Paid F r S T) (u : Paid F r M T) (b : Paid F r q T)
    (g : Paid F r V₀ T) (j : Paid F r J T) (e : ∀ i, (queryRate (S i):ℝ) ≤ T i) :
    Paid F r (fun i => answer (S i) (M i) (q i) (V₀ i) (J i)) T := by
  have h := query_budget e
  have head := paid_headerAt a j e
  have wide := (paid_inspect a j e).fst.fst.snd.snd
  have first := paid_score a u head.fst h
  have last := paid_score a u j h
  have t := paid_stamp a b (paid_branchAt a j h) e
  have v := paid_traceAt a j e
  have l := a.snd.fst.fst.fst.fst
  have z := (g.pair j).thenFixed (Fixed.left.get Fixed.right) h
  exact (((l.pair j).pair (head.pair wide)).pair
    ((first.pair last).pair (t.pair (v.pair z)))).thenFixed
      (fixed_decideParent Fixed.left.fst.fst Fixed.left.fst.snd Fixed.left.snd.fst
        Fixed.left.snd.snd Fixed.right.fst.fst Fixed.right.fst.snd Fixed.right.snd.fst
        Fixed.right.snd.snd.fst Fixed.right.snd.snd.snd) h

theorem paid_savedAt {D : I → Drawer F} (a : Paid F r D T) (j : Paid F r J T)
    (e : ∀ i, (queryRate (D i).1:ℝ) ≤ T i) :
    Paid F r (fun i => savedAt (D i) (J i)) T :=
  (paid_answer a.fst a.snd.fst a.snd.snd.fst a.snd.snd.snd j e).snd

end NR53.Reserve.Strand
