import NR53.SilentSignalPriority
import NR53.ReserveHitCost
import NR53.TapeFold

/-! A single contact reads an entry in the score column and tests the grant using its old rank. -/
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
variable {u₀ : X → Config F} {b₀ : X → Data F} {r₀ : X → Mem ℕ}
  {h₀ : X → Inbox} {j₀ : X → ℕ} {e₀ : X → Reserve.Event} {v₀ : X → Badge}
  {g₀ : X → Bins} {L₁ : I → ℕ}

theorem paid_contact (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T) (c : Paid F x C T) (v : Paid F x V₀ T)
    (j : Paid F x J T) (a : Paid F x N T)
    (e : ∀ i, (lengthFee (U i).1 (ℓ i):ℝ) ≤ T i) :
    Paid F x (fun i => contactAt (fromTable (B i) (U i) (Q i) (H i))
      (dispatchFor (C i) (G i) (V₀ i)) (J i) (N i)) T := by
  have f (i) := (length_parts (U i).1 (ℓ i)).2.trans (e i)
  have t₀ : Budget T := fun i => le_trans (by simp) (f i)
  have y := paid_score h b u.fst r w (a.thenFixed (fixed_unit Fixed.var) t₀)
    (j.thenFixed (Fixed.var.inc (.num 1)) t₀) e
  have p := Fixed.var (F:=F) (X:=Data F × Config F × Badge × ℕ × ℕ)
  have z := p.snd.snd.snd
  have l := fixed_allowed (g₀:=fun _ => fun _ => Reserve.nil) p.snd.fst p.snd.snd.fst z.fst
  exact (b.pair (c.pair (v.pair (a.pair y)))).thenFixed
    ((p.fst.snd.fst.get z.fst).pair (z.fst.pair (l.branch z.snd (.num 0)))) t₀

/-! The delivery loop is charged once per input occurrence, including unsuccessful candidates. Scores and priority comparisons use two different physical tables. -/
set_option maxHeartbeats 750000 in
theorem paid_list (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T) (c : Paid F x C T) (v : Paid F x V₀ T)
    (a : Paid F x A T) (j : Paid F x J T) (l : Paid F x L₁ T)
    (y : Paid F x A₁ T) (d : Paid F x D T) (e : Budget T)
    (m : ∀ i, ((D i).1:ℝ)*(lengthFee (U i).1 (ℓ i):ℝ) ≤ T i) :
    Paid F x (fun i => contactList (fromTable (B i) (U i) (Q i) (H i))
      (dispatchFor (C i) (G i) (V₀ i)) (priorityAt (C i) (B i) (A i))
      (J i) (L₁ i) (A₁ i) (D i)) T := by
  let src := fun i => ((D i,A₁ i),((dropGrid (B i),U i),ℓ i,V i),(C i,V₀ i),A i,J i,L₁ i)
  let time := fun i => (lengthFee (U i).1 (ℓ i):ℝ)
  have t : Budget time := fun i => le_trans (by simp) (length_parts (U i).1 (ℓ i)).2
  let f := fun i z n =>
    Reserve.offer (priorityAt (C i) (B i) (A i)) z
      (contactAt (fromTable (B i) (U i) (Q i) (H i))
        (dispatchFor (C i) (G i) (V₀ i)) (J i) (n-L₁ i))
  have z := Paid.input (F:=F) (T:=T) (a:=src)
  apply ((d.pair y).pair (((b.pair u).pair (w.pair r)).pair
    ((c.pair v).pair (a.pair (j.pair l))))).seq
  refine NR53.Tape.paid_fold (a:=src) (ids:=D) (z:=A₁) (f:=f) (U:=time)
    e t z.fst.fst z.fst.snd m ?_
  let I₀ := I × Inbox × ℕ
  have e₀ : Budget (fun p : I₀ => time p.1) := fun p => t p.1
  have p := Paid.input (F:=F) (T:=fun i : I₀ => time i.1)
    (a:=fun i : I₀ => (src i.1,i.2.1,i.2.2))
  have g := p.fst.snd.fst
  have k := p.fst.snd.snd
  have z' := k.snd.snd
  have n := (p.snd.snd.pair z'.snd).thenFixed (Fixed.left.dec Fixed.right) e₀
  have y := paid_contact (B:=fun i : I₀ => B i.1) (Q:=fun i => Q i.1)
    (H:=fun i => H i.1) (G:=fun i => G i.1)
    (fun i => h i.1) g.fst.fst g.fst.snd g.snd.snd g.snd.fst k.fst.fst k.fst.snd
    z'.fst n (fun _ => le_rfl)
  exact ((k.fst.fst.pair (g.fst.fst.pair k.snd.fst)).pair (p.snd.fst.pair y)).thenFixed
    (fixed_offer Fixed.left.fst Fixed.left.snd.fst Fixed.left.snd.snd
      Fixed.right.fst Fixed.right.snd) e₀

end NR53.Reserve.Splice
