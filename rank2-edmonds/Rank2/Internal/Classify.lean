import Rank2.Internal.Readout

/-! Extract and test the root bag using a concrete three-address
record. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial
open Rank2.Prime (Edge)

abbrev Rooted (d m : ℕ) := Both (Docket d m) (Leads m)
abbrev WithClass (d m : ℕ) := Both (Rooted d m) (Track m)

variable {K : Type} [Field K] [DecidableEq K] {m n d h w j H : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : ℕ[X]} {q : Pool d m}
    {o : Fin m} {D : Inspect (Focus d m) m} {v : Fin 3 → Fin m}

def categorize (d : ℕ) (o : Fin m) : Code (Rooted d m) (Track m) :=
  .seq (.pair (.seq (.seq .fst .fst) (Docket.graph d m)) .snd) (Bag.extract o)

def assemble (d m : ℕ) : Code (WithClass d m) (Booklet d m) :=
  .pair (.pair (.seq .fst .fst) (.seq .snd (roster m))) .snd

def classify (d : ℕ) (o : Fin m) : Code (Rooted d m) (Booklet d m) :=
  .keep (categorize d o) (assemble d m)
def classifyW (m : ℕ) := Docket.graphW m + Bag.extractW m + rosterW m

theorem categorize_ok (hi : Setup g h z a C b) (ho : o.val = 0)
    (hr : Bag.Roots (Edge (Rect.normal a C b)) (v 0) (v 1) (v 2)) :
    Yields g (categorize d o) (Docket.data z a C b,v)
      (Bag.Cluster (Edge (Rect.normal a C b)) (v 0) (v 1) (v 2))
      (Docket.graphW m+Bag.extractW m) (max h 12) := by
  have hl := Peek.fst (A := Docket d m) (B := Leads m) g (Docket.data z a C b) v
  have ht := Cost.snd (A := Docket d m) (B := Leads m) (y := v)
    (g := g) (h := 0) (Docket.data z a C b) (fun _ => trivial)
  have hf := ((Docket.graph_ok hi.low.1).pull hl.left).pair ht
  exact (Yields.seq hf (Bag.extract_ok g ho hr)).weaken le_rfl (by omega)

theorem classify_ok (hi : Setup g h z a C b) (ho : o.val = 0)
    (hr : Bag.Roots (Edge (Rect.normal a C b)) (v 0) (v 1) (v 2)) :
    ∃ (f : Fin m → Fin m) (r : Directory m) (n : ℕ) (σ : Fin n → Fin m),
      Bag.Cluster (Edge (Rect.normal a C b)) (v 0) (v 1) (v 2) f ∧
      Lists r σ ∧ Slots (Bag.heads f) σ ∧
      Cost g (classify d o) (Docket.data z a C b,v) (booklet z a C b r f)
        (classifyW m) (max h 12) := by
  obtain ⟨f,hc,hf⟩ := categorize_ok hi ho hr
  obtain ⟨r,n,σ,hl,hs,ht⟩ := roster_ok g f ho
  have hx := Peek.fst (A := Rooted d m) (B := Track m) g (Docket.data z a C b,v) f
  have hy := Peek.snd (A := Rooted d m) (B := Track m) g (Docket.data z a C b,v) f
  have hh := ((hx.left.cost hi.low).pair (ht.pull hy)).pair (hy.cost (low_track g f))
  exact ⟨_,_,_,_,hf,hl,hs,(hc.keep hh).weaken (by unfold classifyW; omega) (by omega)⟩

def attack (hd : 6 ≤ d) (o : Fin m) (q : Pool d m) (D : Inspect (Focus d m) m) :
    Inspect (Rooted d m) m :=
  .seq (classify d o) (examine hd o q D)
def attackW (m w j : ℕ) := classifyW m + examineW m w j
def attackH (P : ℕ[X]) (m h d H : ℕ) := max (max h 12) (examineH P m h d H)

theorem attack_ok (hi : Setup g h z a C b) (hd : 6 ≤ d) (ho : o.val = 0)
    (he : Expose.Reveal) (hq : Library q w P) (hD : Focused g D z a C b j H)
    (ha : Atomic (system hi.pairwise hi.active) Set.univ)
    (hl : Linked (system hi.pairwise hi.active) Set.univ)
    (hn : ¬Naji.Prime (Edge (Rect.normal a C b)))
    (hr : Roots (Rect.normal a C b) (v 0) (v 1) (v 2)) :
    Checks g (attack hd o q D) (Docket.data z a C b,v) a C b False
      (attackW m w j) (attackH P m h d H) := by
  obtain ⟨f,r,n,σ,hc,hr',hs,ht⟩ := classify_ok hi ho
    (roots hi.pairwise hi.active hl hr)
  exact Checks.seq ht (examine_ok hi hd o he hq hD ha hn hr' hc hs hr.xdef)

end Rank2.Internal.Sack
