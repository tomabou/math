import NR53.SilentPopTest
import NR53.ReserveNextPin
import NR53.ReserveGatherCost
import NR53.SilentSignalList
import NR53.ReserveSignalCost
import NR53.ReserveExpand
import NR53.GatePaintAdmit

/-! A waking notification reads the first pin and a single implicit card, then writes one header and pushes a single handle. -/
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

section
variable {C : I → Config F} {G : I → Bins} {H : I → Agenda}
  {Y₀ : I → Mem Bool} {c : Config F} {g : OrderTree.Log.Book} {α : ℕ}
  {tips : Mem ℕ}
variable {V₀ : I → Badge} {v : Badge} {z : Agenda} {Z : I → Bins}
  {O : I → Office F} {y : Foyer F} {A₁ : I → Inbox} {A₂ : I → Sides}

theorem paid_dormant (b : Paid F x (fun i => dropGrid (B i)) T)
    (u : Paid F x U T) (k : Paid F x K T) (a : Paid F x N T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => dormant (fromTable (B i) (U i) (Q i) (H i)) (K i) (N i)) T :=
  (paid_card (B:=B) b u k a e l).thenFixed (Fixed.var.snd.fst.eq (.num 0))
    (fun i => (access_budget (fun i => (U i).1.1.1) i).trans (e i))

theorem paid_refill (b : Paid F x (fun i => dropGrid (B i)) T)
    (u : Paid F x U T) (k : Paid F x K T) (a : Paid F x A₁ T) (d : Paid F x H T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i =>
      let z := fromTable (B i) (U i) (Q i) (H i)
      (refill (B i) (U i) z (K i) (A₁ i),(ringAt z (K i) (A₁ i)).2)) T := by
  have h : Budget T := fun i => (access_budget (fun i => (U i).1.1.1) i).trans (e i)
  have g := paid_dormant (B:=B) (Q:=Q) (H:=H) b u k
    (a.fst.thenFixed (fixed_peek Fixed.var) h) e l
  have w := a.thenFixed (fixed_pin Fixed.var) h
  have v := Fixed.var (F:=F) (X:=Data F × Tablet F × Agenda × Pin)
  have y := v.snd.fst
  have j := v.snd.snd.snd
  have m := v.snd.snd.fst
  have r := y.fst.pair (y.snd.fst.pair ((fixed_openAt v.fst y.snd.snd.fst j.fst j.snd).pair
    ((v.fst.snd.fst.get j.fst).pushId y.snd.snd.snd)))
  have z := ((v.fst.snd.fst.get j.fst).pushId m.fst).pair m.snd
  have p := (b.pair (u.pair (d.pair w))).thenFixed (r.pair z) h
  refine ((g.pair (p.pair (u.pair d))).thenFixed
    (Fixed.left.branch Fixed.right.fst Fixed.right.snd) h).congr ?_
  intro i
  simp only [refill,ringAt]
  split <;> rfl

/-! Charge one directory query per old entry of the side being pruned. -/
set_option maxHeartbeats 720000 in
theorem paid_clear (b : Paid F x (fun i => dropGrid (B i)) T)
    (u : Paid F x U T) (k : Paid F x K T) (d : Paid F x D T) (h : Budget T)
    (l : ∀ i, ((D i).1:ℝ)*(Front.Look.toll (K i) (U i):ℝ) ≤ T i) :
    Paid F x (fun i => gather (dormant (fromTable (B i) (U i) (Q i) (H i)) (K i))
      blank (D i)) T := by
  let src := fun i => (dropGrid (B i),U i,K i,D i)
  let time := fun i => (Front.Look.toll (K i) (U i):ℝ)
  have p := Paid.input (F:=F) (T:=T) (a:=src)
  apply (b.pair (u.pair (k.pair d))).seq
  have e (i) : (access (U i).1.1.1:ℝ) ≤ (Front.Look.toll (K i) (U i):ℝ) :=
    Nat.cast_le.mpr (Nat.le_add_left ..)
  have g (i) : (K i:ℝ) ≤ (Front.Look.toll (K i) (U i):ℝ) :=
    Nat.cast_le.mpr (Nat.le_add_right ..)
  refine paid_gather (f:=fun i => dormant (fromTable (B i) (U i) (Q i) (H i)) (K i))
    (x:=src) (D:=D) (J₁:=fun _ => blank)
    (V:=time) (fixed_blank.paid src h)
    p.snd.snd.snd h (fun i => (access_budget (fun i => (U i).1.1.1) i).trans (e i)) l ?_
  have p₀ := Paid.input (F:=F) (T:=fun i : I × ℕ => time i.1) (a:=fun i : I × ℕ => (src i.1,i.2))
  exact paid_dormant (I:=I × ℕ) (B:=fun i => B i.1) (U:=fun i => U i.1) (K:=fun i => K i.1)
    (Q:=fun i => Q i.1) (H:=fun i => H i.1) (N:=Prod.snd)
    p₀.fst.fst p₀.fst.snd.fst p₀.fst.snd.snd.fst p₀.snd
    (fun i => e i.1) (fun i => g i.1)

/-! Read the adjacent list and the pruned opposite list. The bound charges for all old opposite entries, including removed ones. -/
section
variable {u₀ : X → Config F} {b₀ : X → Data F} {r₀ : X → Mem ℕ}
  {h₀ : X → Inbox} {j₀ : X → ℕ} {e₀ : X → Reserve.Event} {v₀ : X → Badge}
  {g₀ : X → Bins} {L₁ : I → ℕ}

def perTest (p : Tablet F) (k ℓ : ℕ) := k + lengthFee p.1 ℓ

def oldCells (c : Config F) (s : Sides) (j : ℕ) := (sideAt s (across c j)).1.1

set_option maxHeartbeats 650000 in
theorem paid_signals (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T) (c : Paid F x C T) (v : Paid F x V₀ T)
    (a : Paid F x A T) (j : Paid F x J T) (q : Paid F x Q T)
    (y : Paid F x A₁ T) (s : Paid F x A₂ T) (e : Budget T)
    (m : ∀ i, ((oldCells (C i) (A₂ i) (J i) * perTest (U i) (C i).2.2.2 (ℓ i):ℕ):ℝ) ≤ T i)
    (g : ∀ i, ((degree (Q i) (J i+1) * lengthFee (U i).1 (ℓ i):ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => signals (fromTable (B i) (U i) (Q i) (H i))
      (dispatchFor (C i) (G i) (V₀ i)) (priorityAt (C i) (B i) (A i))
      (J i) (A₁ i) (A₂ i)) T := by
  have f := (c.pair j).thenFixed (fixed_across Fixed.left Fixed.right) e
  have z := (s.pair f).thenFixed (fixed_side Fixed.left Fixed.right) e
  have z₀ := (q.pair j).thenFixed (Fixed.left.get (Fixed.right.inc (.num 1))) e
  have p := paid_clear (B:=B) (Q:=Q) (H:=H) b u c.snd.snd.snd z.fst e (fun i => by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.le_add_right ..) _))).trans (m i))
  have l := paid_list (B:=B) (Q:=Q) (H:=H) (G:=G) h b u r w c v a j
    ((Fixed.num 1).paid x e) y z₀.fst e (fun i => by rw [← Nat.cast_mul];exact g i)
  refine (paid_list (B:=B) (Q:=Q) (H:=H) (G:=G) h b u r w c v a j
    ((Fixed.num 0).paid x e) l p.fst e ?_).pair
    ((s.pair (f.pair p)).thenFixed (fixed_putSide Fixed.left Fixed.right.fst Fixed.right.snd) e)
  intro i
  rw [← Nat.cast_mul]
  have y₀ := (gather_spec (dormant (fromTable (B i) (U i) (Q i) (H i)) (C i).2.2.2)
    blank_exact (sideAt (A₂ i) (across (C i) (J i))).1).2.1
  rw [show blank.1.1 = 0 from rfl,zero_add] at y₀
  exact (Nat.cast_le.mpr (Nat.mul_le_mul y₀ (Nat.le_add_left ..))).trans (m i)

end

/-! Only the successful expansion of a group traverses its bin. Duplicate candidates use the already set mark. -/
theorem paid_grow (z : Paid F x (fun i => dropGrid (B i)) T) (f : Paid F x U T) (u : Paid F x K T)
    (d : Paid F x H T) (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (h : Budget T) (b : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => grow (asOffice (B i) (U i)) (K i) (H i)) T := by
  have j := d.fst.thenFixed (fixed_peek Fixed.var) h
  have c := (paid_card (B:=B) z f u j e b).snd.snd
  have p := Fixed.var (F:=F) (X:=Data F × ℕ × Bool × Mem Bool)
  have s := p.snd.fst
  have a := s.lt p.fst.fst.fst
  have r := p.snd.snd.snd.get (p.fst.snd.fst.get s)
  exact (z.pair (j.pair (c.pair d.snd))).thenFixed
    ((a.both p.snd.snd.fst).both r.neg) h

theorem paid_expand (u : Paid F x G T) (z : Paid F x (fun i => dropGrid (B i)) T) (f : Paid F x U T) (k : Paid F x K T)
    (d : Paid F x H T) (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (h : Budget T) (b : ∀ i, (K i:ℝ) ≤ T i)
    (l : ∀ i, (added (G i) (asOffice (B i) (U i)) (K i) (H i):ℝ) ≤ T i) :
    Paid F x (fun i => expand (G i) (asOffice (B i) (U i)) (K i) (H i)) T := by
  have j := d.fst.thenFixed (fixed_peek Fixed.var) h
  have c := (z.pair j).thenFixed (Fixed.left.snd.fst.get Fixed.right) h
  have p := d.fst.thenFixed (fixed_pop Fixed.var) h
  have r := (u.pair c).thenFixed (Fixed.left.get Fixed.right) h
  have a := (d.snd.pair c).thenFixed (Fixed.left.put Fixed.right (.bit true)) h
  apply Paid.choose h (paid_grow (B:=B) z f k d e h b)
  · apply Paid.pair _ (a.pull Subtype.val)
    exact paid_load (p.pull Subtype.val) (r.pull Subtype.val) (fun i => h i.val) fun i => by
      simpa only [added,ite_eq_left i.property] using l i.val
  · exact (p.pair d.snd).pull Subtype.val

end

/-! State of the compact controller. The mathematical office and the permission predicate are projections only. -/
section
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}

abbrev Settings (F : Type) := OrderTree.Log.Printer F × Bins × Badge × Mem ℕ
abbrev LineUp (F : Type) := (Tablet F × OrderTree.Log.Marks) × Agenda × Inbox × Sides
def tableOf (a : Data F) (f : LineUp F) := fromTable a f.1.1 f.1.2.1 f.2.1
def frontOf (a : Data F) (f : LineUp F) : Foyer F := (tableOf a f,f.2.2)
def rulesOf (h : Settings F) := dispatchFor h.1.2 h.2.1 h.2.2.1
def priorityOf (a : Data F) (h : Settings F) := priorityAt h.1.2 a h.2.2.2
def keyOf (f : LineUp F) := peek f.2.1.1
def ready (a : Data F) (h : Settings F) (f : LineUp F) :=
  permit (tableOf a f) (rulesOf h)
def queueAt (a : Data F) (h : Settings F) (f : LineUp F) :=
  rest (tableOf a f) (rulesOf h)
def checkFee (a : Data F) (h : Settings F) (f : LineUp F) :=
  popFee (tableOf a f) (rulesOf h)
def marksAt (h : Settings F) (f : LineUp F) :=
  OrderTree.Log.admitMarks (h.1,f.1.2,keyOf f)
def rowAtKey (h : Settings F) (f : LineUp F) := decide (keyOf f < h.1.2.2.1)

def reawaken (a : Data F) (h : Settings F) (f : LineUp F) : LineUp F :=
  let k := h.1.2.2.2.2
  let v := tableOf a f
  let l := f.2.2.1
  ((refill a f.1.1 v k l,f.1.2),(ringAt v k l).2,Reserve.later l,f.2.2.2)

def takeOff (a : Data F) (h : Settings F) (f : LineUp F) : LineUp F :=
  (f.1,queueAt a h f,f.2.2)

def entryAt (a : Data F) (h : Settings F) (f : LineUp F) (p : Tablet F) (d : Ids) :=
  fromTable a p (marksAt h f).1 (d,(queueAt a h f).2)

def accepted (a : Data F) (h : Settings F) (f : LineUp F) (p : Tablet F) (d : Ids) :
    LineUp F :=
  let z := entryAt a h f p d
  ((p,marksAt h f),z.2,signals z (rulesOf h) (priorityOf a h) (keyOf f) f.2.2.1 f.2.2.2)

def approval (a : Data F) (h : Settings F) (f : LineUp F) (t : ℕ) (p : Tablet F) (d : Ids) :=
  Transmission a f.1.1 (marksAt h f).1 h.1.2.2.2.2 (keyOf f) (rowAtKey h f)
    (queueAt a h f).1 t p d

def acceptFee (a : Data F) (h : Settings F) (f : LineUp F) (t : ℕ) :=
  checkFee a h f + (amount h.1.2 (keyOf f) +
    feeAt (marksAt h f).1 h.1.2.2.2.2 (keyOf f) t) + sideWork h.1.2 f.2.2.2 (keyOf f)
def fileFee (h : Settings F) (f : LineUp F) :=
  OrderTree.Log.placeCost (insertion f.1.1 (keyOf f) (rowAtKey h f))

/-! The branch is determined by two tests. Successful responses carry their own input-dependent ascent length. -/
inductive Hop (a : Data F) (h : Settings F) (f : LineUp F) : LineUp F → ℕ → ℕ → Prop where
  | ring : f.2.1.1.1 = 0 → 0 < f.2.2.1.1.1 → Hop a h f (reawaken a h f) (h.1.2.2.2.2+1) 0
  | drop : 0 < f.2.1.1.1 → ready a h f ≠ true → Hop a h f (takeOff a h f) (checkFee a h f) 0
  | accept {p : Tablet F} {d : Ids} {t : ℕ} :
      0 < f.2.1.1.1 → ready a h f = true → approval a h f t p d →
      Hop a h f (accepted a h f p d) (acceptFee a h f t) (fileFee h f)

def checking (f : LineUp F) := !(decide (f.2.1.1.1 = 0) && decide (f.2.2.1.1.1 = 0))
def lineHeight (f : LineUp F) := f.1.1.1.1.1
def lineRate (h : Settings F) (f : LineUp F) (ℓ : ℕ) :=
  perTest f.1.1 h.1.2.2.2.2 ℓ + access h.1.1.1

theorem approve_height {h : Settings F} {f : LineUp F} (r : approval a h f t p d₀) :
    p.1.1.1 = lineHeight f := by
  obtain ⟨_,y,_,g,_,rfl,_⟩ := r
  change y.1.1.1 = _
  rw [g.fixed.1]
  rfl

theorem Hop.height {h : Settings F} {f f' : LineUp F} (v : Hop a h f f' t j) :
    lineHeight f' = lineHeight f := by
  cases v with
  | ring =>
    unfold lineHeight reawaken
    dsimp only
    rw [refill_fixed]
  | drop => rfl
  | accept _ _ r => exact approve_height r

theorem Hop.busy {h : Settings F} {f f' : LineUp F} (v : Hop a h f f' t j) :
    checking f = true := by
  cases v <;> simp [checking] <;> omega

end

end NR53.Reserve.Splice
