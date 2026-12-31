import NR53.SilentTransferValue
import NR53.SilentOriginPrice

/-! Pay for the inverse and forward lookups and then test the projected coefficient of exactly one output. -/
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
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}

theorem paid_detection (b : Paid F x (fun i => dropGrid (B i)) T)
    (s : Paid F x S T) (d : Paid F x D₀ T) (j : Paid F x J T) (t : Paid F x K T)
    (e : ∀ i, (access (S i).1.1:ℝ) ≤ T i) :
    Paid F x (fun i => reaches (shiftsOf (D₀ i)) (history (B i) (S i)) (J i) (K i)) T := by
  have l : Budget T := fun i => (access_budget (fun i => (S i).1.1) i).trans (e i)
  have r := paid_back s t e
  have u := paid_single (B:=B) b s r l e
  have v := Fixed.var (F:=F) (X:=Pane F × ShiftSource F × ℕ × ℕ × ℕ)
  exact (u.pair (d.pair (j.pair (t.pair r)))).thenFixed
    (fixed_transfer v.fst v.snd.fst v.snd.snd.fst v.snd.snd.snd.fst v.snd.snd.snd.snd) l

/-! Scan the newly occupied interval with one paid coefficient test per time, retaining the first successful time. -/
set_option maxHeartbeats 700000 in
theorem paid_moved (b : Paid F x (fun i => dropGrid (B i)) T)
    (s : Paid F x S T) (d : Paid F x D₀ T) (j : Paid F x J T) (l : Paid F x K T)
    (h : Budget T)
    (e : ∀ i, (((S i).2.1-K i:ℕ):ℝ) * access (S i).1.1 ≤ T i) :
    Paid F x (fun i => movedName (shiftsOf (D₀ i)) (history (B i) (S i)) (K i) (J i)) T := by
  apply (b.pair (s.pair (d.pair (j.pair l)))).seq
  let X₀ := Data F × Strip F × ShiftSource F × ℕ × ℕ
  let count := fun i => (S i).2.1 - K i
  let step := fun (i : I) (k y : ℕ) =>
    if decide (y = 0) && reaches (shiftsOf (D₀ i)) (history (B i) (S i)) (J i) (K i+k)
    then K i+k else y
  have u := Fixed.var (F:=F) (X:=X₀)
  have a := access_budget (fun i => (S i).1.1)
  refine Alarm.simple_scan (count:=count) (fun _ => 0) step h a e
    ((u.snd.fst.snd.fst.dec u.snd.snd.snd.snd).paid _ h)
    ((Fixed.num 0).paid _ h) ?_
  have z := Fixed.var (F:=F) (X:=(X₀ × ℕ) × ℕ)
  have p := z.fst.fst
  have y := p.snd.snd.snd.snd.inc z.fst.snd
  have m : Budget (fun i : Tick count => (access (S i.1).1.1:ℝ)) := fun i => a i.1
  let f := fun i : Tick count => (((dropGrid (B i.1),S i.1,D₀ i.1,J i.1,K i.1),i.2.val),
    scan 0 (step i.1) i.2.val)
  have t := paid_detection (B:=fun i : Tick count => B i.1) (p.fst.paid f m)
    (p.snd.fst.paid f m) (p.snd.snd.fst.paid f m) (p.snd.snd.snd.fst.paid f m)
    (y.paid f m) (fun _ => le_rfl)
  have v := Fixed.var (F:=F) (X:=((X₀ × ℕ) × ℕ) × Bool)
  exact (Paid.input.pair t).thenFixed (((v.fst.snd.eq (.num 0)).both v.snd).branch
    (v.fst.seq y) v.fst.snd) m

/-! Each iteration adds at most one output and preserves all maps used to read the old labels. -/
theorem Hop.labels (v : Hop a h f f' t j) :
    f'.1.1.2.1 = f.1.1.2.1 ∧ f'.1.1.1.2.1 ≤ f.1.1.1.2.1+t := by
  have e := v.positive
  cases v with
  | ring =>
    unfold reawaken
    dsimp only
    rw [refill_fixed]
    refine ⟨?_,Nat.le_add_right ..⟩
    unfold refill
    split <;> rfl
  | drop => exact ⟨rfl,Nat.le_add_right ..⟩
  | accept _ _ y =>
    obtain ⟨_,z,_,s,_,rfl,_⟩ := y
    refine ⟨s.fixed.2,?_⟩
    change z.1.2.1+1 ≤ f.1.1.1.2.1 + _
    rw [s.fixed.1]
    exact Nat.add_le_add_left e _

theorem March.labels (v : March a h f f' l t j) :
    f'.1.1.2.1 = f.1.1.2.1 ∧ f'.1.1.1.2.1 ≤ f.1.1.1.2.1+t ∧
    lineHeight f' = lineHeight f := by
  induction v with
  | stop => exact ⟨rfl,le_rfl,rfl⟩
  | take d _ ih =>
    exact ⟨ih.1.trans d.labels.1,by have := d.labels.2;omega,ih.2.2.trans d.height⟩

/-! Discard the exhausted queues and use an explicit exception for the one old name. No materialized scan mask is needed. -/
def idlePart (f : LineUp F) : Pause F := (f.1,f.2.2.2)

def markName (p : Pause F) (i t : ℕ) : Pause F := ((setName p.1.1 i t,p.1.2),p.2)

def renameOutput (a : Data F) (d : ShiftSource F) (f : LineUp F) (l i : ℕ) :=
  afterName f i (movedName (shiftsOf d) (history a f.1.1.1) l i)

theorem fixed_markName {u : X → Pause F}
    (z : Fixed F u) (j : Fixed F j₁) (t : Fixed F t₁) :
    Fixed F (fun x => markName (u x) (j₁ x) (t₁ x)) := by
  have p := z.fst.fst
  have h := p.snd.fst
  have y := h.fst.pair (h.snd.fst.pair (h.snd.snd.put j t))
  exact ((p.fst.pair (y.pair p.snd.snd)).pair z.fst.snd).pair z.snd

/-! A logical initial mask refines to a sparse array plus a single lookup at the next group. -/
section
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}

def layer (Y : Mem Bool) (z : Agenda) : Agenda :=
  (z.1,fun i => Y i || z.2 i)

def touchAt (Y : Mem Bool) (z : Agenda) (i : ℕ) : Agenda :=
  (z.1,store z.2 i (Y i || z.2 i))

def touch (a : Data F) (Y : Mem Bool) (f : LineUp F) : LineUp F :=
  (f.1,touchAt Y f.2.1 (a.2.1 (keyOf f)),f.2.2)

def overlay (Y : Mem Bool) (f : LineUp F) : LineUp F := (f.1,layer Y f.2.1,f.2.2)

theorem layer_touch (Y : Mem Bool) (z : Agenda) (i : ℕ) :
    layer Y (touchAt Y z i) = layer Y z := by
  refine Prod.ext rfl (funext fun j => ?_)
  change (Y j || store z.2 i (Y i || z.2 i) j) = (Y j || z.2 j)
  by_cases e : j = i
  · subst j
    rw [store_same]
    cases Y i <;> rfl
  rw [store_other _ _ e]

theorem overlay_touch (a : Data F) (Y : Mem Bool) (f : LineUp F) :
    overlay Y (touch a Y f) = overlay Y f :=
  congrArg (fun z => (f.1,z,f.2.2)) (layer_touch Y f.2.1 (a.2.1 (keyOf f)))

theorem grow_touch (o : Office F) (k : ℕ) (Y : Mem Bool) (z : Agenda) :
    grow o k (touchAt Y z (room o (peek z.1))) = grow o k (layer Y z) := by
  simp only [grow,touchAt,layer,store_same]
  rfl

/-! Materializing one group needs a single initial snapshot header and one scalar update, irrespective of the number of groups. -/
theorem paid_touch (b : Paid F x (fun i => dropGrid (B i)) T)
    (u : Paid F x U T) (k : Paid F x K T) (d : Paid F x E₁ T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) (l : ∀ i, (K i:ℝ) ≤ T i) :
    Paid F x (fun i => touch (B i) (wideMask (B i) (K i) (U i)) (E₁ i)) T := by
  have h : Budget T := fun i => (access_budget (fun i => (U i).1.1.1) i).trans (e i)
  have j := d.snd.fst.fst.thenFixed (fixed_peek Fixed.var) h
  have m := (b.pair j).thenFixed (Fixed.left.snd.fst.get Fixed.right) h
  have y := (paid_card (B:=B) b u k m e l).snd.snd
  have p := Fixed.var (F:=F) (X:=Mem Bool × ℕ × Bool)
  have a := (d.snd.fst.snd.pair (m.pair y)).thenFixed
    (p.fst.put p.snd.fst (p.snd.snd.either (p.fst.get p.snd.fst))) h
  exact d.fst.pair ((d.snd.fst.fst.pair a).pair d.snd.snd)

end

end NR53.Reserve.Splice
