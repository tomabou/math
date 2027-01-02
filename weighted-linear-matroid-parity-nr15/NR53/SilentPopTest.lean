import NR53.SilentMaskLookup
import NR53.ReserveChoiceStep

/-! The candidate test on the implicit office reads one card and one order key. The policy is also read pointwise. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {C : I → Config F} {G : I → Bins} {H : I → Agenda}
  {Y₀ : I → Mem Bool} {c : Config F} {g : OrderTree.Log.Book} {α : ℕ}
  {tips : Mem ℕ}
variable {V₀ : I → Badge} {v : Badge} {z : Agenda} {Z : I → Bins}
  {O : I → Office F} {y : Foyer F} {A₁ : I → Inbox} {A₂ : I → Sides}

def dispatchFor (c : Config F) (g : Bins) (v : Badge) : Policy F :=
  (c,g,applies c v)

def fromTable (a : Data F) (p : Tablet F) (q : Index) (z : Agenda) : Queue F :=
  ((asOffice a p,q),z)

theorem paid_candidate (b : Paid F x (fun i => dropGrid (B i)) T)
    (u : Paid F x U T) (k : Paid F x K T) (a : Paid F x N T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => candidate (asOffice (B i) (U i)) (K i) (N i)) T := by
  have h := paid_card (B:=B) b u k a e l
  have t₀ : Budget T := fun i => (access_budget (fun i => (U i).1.1.1) i).trans (e i)
  have j := paid_when u.fst a e
  have v := Fixed.var (F:=F) (X:=Data F × ℕ × Header × ℕ)
  have r := v.snd.snd.fst
  have i := v.snd.fst
  have q := (r.snd.fst.eq (.num 0)).neg.both (r.snd.snd.branch
    (i.eq r.fst).neg (i.eq (v.fst.snd.fst.get i)))
  exact (b.pair (a.pair (h.pair j))).thenFixed (q.both
    (((Fixed.num 0).lt v.snd.snd.snd).neg)) t₀

theorem paid_permit (b : Paid F x (fun i => dropGrid (B i)) T)
    (u : Paid F x U T) (c : Paid F x C T) (d : Paid F x H T)
    (v : Paid F x V₀ T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, ((C i).2.2.2:ℝ) ≤ T i) :
    Paid F x (fun i => permit (fromTable (B i) (U i) (Q i) (H i))
      (dispatchFor (C i) (G i) (V₀ i))) T := by
  have t₀ : Budget T := fun i => (access_budget (fun i => (U i).1.1.1) i).trans (e i)
  have j := d.fst.thenFixed (fixed_peek Fixed.var) t₀
  have y := paid_candidate (B:=B) b u c.snd.snd.snd j e l
  have a := Fixed.var (F:=F) (X:=Data F × Config F × Badge × ℕ × Bool)
  have z := a.snd.snd.snd
  exact (b.pair (c.pair (v.pair (j.pair y)))).thenFixed
    (((z.fst.lt a.fst.fst.fst).both (fixed_applies a.snd.fst a.snd.snd.fst z.fst)).both z.snd) t₀

end NR53.Reserve.Splice
