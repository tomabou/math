import NR53.BundleBriefLine
import NR53.ReserveEntryQuery
import NR53.SilentSignalList
import NR53.SpliceNameMap

/-! A direct probe may need a temporary fan. The existing adjacency cache is used as the initial value. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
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
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {ZZ : I → Pause F} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}
variable {Z : I → Mem Bool} {A₁ : I → Inbox} {c₀ : X → Reserve.Config F}
variable {v₀ : X → Badge} {r₀ : X → Mem ℕ} {e₀ : X → Reserve.Event} {b₂ : X → Mem Bool}
  {h₀ : X → Inbox} {y₂ : X → ℕ} {b₃ : X → Data F} {m₂ : X → Splice.Settings F}

def temporary (q : Index) (c : Reserve.Config F) (y : Mem Bool) (j : ℕ) :=
  if y j then Reserve.fan c.2.1 c.2.2.1 j q else q

theorem temporary_eq (w : Queue F) (c : Reserve.Config F) (y : Mem Bool) (j : ℕ) :
    (localQueue w c y j).1.2 = temporary w.1.2 c y j := by
  unfold localQueue temporary
  split <;> rfl

theorem paid_temporary (w : Paid F x Q T) (c : Paid F x C T) (b : Paid F x Z T)
    (a : Paid F x N T) (h : Budget T) (u : ∀ i, (localCost (C i) (Z i) (N i):ℝ) ≤ T i) :
    Paid F x (fun i => temporary (Q i) (C i) (Z i) (N i)) T := by
  have e := (b.pair a).thenFixed (Fixed.left.get Fixed.right) h
  apply Paid.split h e
  · let S := {i // Z i (N i) = true}
    let f := fun j : S => j.val
    let p := Fixed.var (F:=F) (X:=Reserve.Config F × ℕ × Index)
    have q := ((c.pair (a.pair w)).pull f).seq
      (paid_fan p.fst.snd.fst p.fst.snd.snd.fst p.snd.fst p.snd.snd
        (fun i => h i) (fun i => by
          simpa only [localCost,ite_eq_left i.property] using u i.val))
    exact q.congr fun i => (ite_eq_left i.property).symm
  exact (w.pull Subtype.val).congr fun i => (ite_eq_right i.property).symm

def scaleProbe (p : Tablet F) (h : Splice.Settings F) (ℓ : ℕ) := perTest p h.1.2.2.2.2 ℓ
def quantity (q : Index) (c : Reserve.Config F) (y : Mem Bool) (i : ℕ) :=
  degree q (i+1) + c.2.2.2 + 1 + 2 * localCost c y i
def response (p : Tablet F) (q : Index) (h : Splice.Settings F) (ℓ : ℕ) (y : Mem Bool) (i : ℕ) :=
  quantity q h.1.2 y i * scaleProbe p h ℓ

theorem scale_pos (p : Tablet F) (h : Splice.Settings F) (ℓ : ℕ) :
    1 ≤ scaleProbe p h ℓ := by
  unfold scaleProbe perTest lengthFee;omega

theorem response_pos (p : Tablet F) (q : Index) (h : Splice.Settings F) (ℓ : ℕ)
    (y : Mem Bool) (i : ℕ) : 1 ≤ response p q h ℓ y i :=
  Nat.mul_pos (by unfold quantity;omega) (scale_pos ..)

/-! Include the scope-grid read, the order lookup and the length of the temporary fan in the price of a probe. -/
theorem response_parts (a : Data F) (p : Tablet F) (q : Index) (h : Splice.Settings F)
    (ℓ : ℕ) (y : Mem Bool) (i : ℕ) :
    let u := response p q h ℓ y i
    access p.1.1.1 ≤ u ∧ h.1.2.2.2.2 ≤ u ∧ localCost h.1.2 y i ≤ u ∧
      Splice.bill p.1 ℓ (temporary q h.1.2 y i) i ≤ u := by
  let v := quantity q h.1.2 y i
  have z : v ≤ response p q h ℓ y i := Nat.le_mul_of_pos_right _ (scale_pos ..)
  have z' : scaleProbe p h ℓ ≤ response p q h ℓ y i :=
    Nat.le_mul_of_pos_left _ (show 0 < v by unfold v quantity;omega)
  have l := local_bill (unloaded a h.1.2.2.2.2 p q) h.1.2 y i
  rw [queryFee,temporary_eq] at l
  change degree (temporary q h.1.2 y i) (i+1) + h.1.2.2.2.2 + 1 ≤ v at l
  dsimp only
  refine ⟨le_trans ?_ z',le_trans ?_ z',le_trans ?_ z,?_⟩
  · unfold scaleProbe perTest lengthFee;omega
  · exact Nat.le_add_right ..
  · unfold v quantity;omega
  exact Nat.mul_le_mul (show degree (temporary q h.1.2 y i) (i+1) ≤ v by omega) (Nat.le_add_left ..)

theorem paid_value (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x Q T) (m : Paid F x M T) (y : Paid F x Z T) (j : Paid F x N T)
    (e : ∀ i, (response (U i) (Q i) (M i) (ℓ i) (Z i) (N i):ℝ) ≤ T i) :
    Paid F x (fun i => heardAt
      (localQueue (unloaded (B i) (M i).1.2.2.2.2 (U i) (Q i)) (M i).1.2 (Z i) (N i)) (N i)) T := by
  have g : Budget T := fun i => le_trans (by simp) ((Nat.cast_le.mpr (response_pos (U i) (Q i) (M i) (ℓ i) (Z i) (N i))).trans (e i))
  have part (i) := response_parts (B i) (U i) (Q i) (M i) (ℓ i) (Z i) (N i)
  have a := paid_temporary q m.fst.snd y j g (fun i => (Nat.cast_le.mpr (part i).2.2.1).trans (e i))
  have k := Splice.paid_ask h b u.fst r w (j.thenFixed (fixed_unit Fixed.var) g)
    a j g (fun i => (Nat.cast_le.mpr (part i).2.2.2).trans (e i))
  exact k.fst.fst.congr fun i => by rw [heardAt,local_data,temporary_eq];rfl

/-! The actual notification for a single direct probe, including the dormant-bit test and the current badge. -/
def dispatchEntry (a : Data F) (p : Tablet F) (q : Index) (h : Splice.Settings F)
    (y : Mem Bool) (i : ℕ) :=
  Reserve.entryAt (unloaded a h.1.2.2.2.2 p q) (rulesOf h) y i

theorem entry_value (a : Data F) (p : Tablet F) (q : Index) (h : Splice.Settings F)
    (y : Mem Bool) (i : ℕ) :
    let w := unloaded a h.1.2.2.2.2 p q
    let k := h.1.2.2.2.2
    let t := heardAt (localQueue w h.1.2 y i) i
    dispatchEntry a p q h y i =
      if allowed (rulesOf h) i && !(indirect h.1.2 y i) then
        (a.2.1 i,i,if decide ((Reserve.card (asOffice a p) k i).2.1 = 0) then t else 0)
      else (0,0,0) := by
  simp only [dispatchEntry,Reserve.entryAt,rulesOf,dispatchFor,heardEvent,listen,
    dormant,local_data]
  rfl

set_option maxHeartbeats 850000 in
theorem paid_immediate (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x Q T) (m : Paid F x M T) (y : Paid F x Z T) (j : Paid F x N T)
    (e : ∀ i, (response (U i) (Q i) (M i) (ℓ i) (Z i) (N i):ℝ) ≤ T i) :
    Paid F x (fun i => dispatchEntry (B i) (U i) (Q i) (M i) (Z i) (N i)) T := by
  have g : Budget T := fun i => le_trans (by simp)
    ((Nat.cast_le.mpr (response_pos (U i) (Q i) (M i) (ℓ i) (Z i) (N i))).trans (e i))
  have part (i) := response_parts (B i) (U i) (Q i) (M i) (ℓ i) (Z i) (N i)
  have a := Splice.paid_card (B:=B) b u m.fst.snd.snd.snd.snd j
    (fun i => (Nat.cast_le.mpr (part i).1).trans (e i))
    (fun i => (Nat.cast_le.mpr (part i).2.1).trans (e i))
  have t := paid_value h b u r w q m y j e
  let p := Fixed.var (F:=F) (X:=Data F × Splice.Settings F × Mem Bool × ℕ × ℕ × ℕ)
  have z := p.snd.fst
  have i := p.snd.snd.snd.fst
  have d := (Splice.fixed_allowed (g₀:=fun _ => fun _ => Reserve.nil)
    z.fst.snd z.snd.snd.fst i).both (fixed_indirect z.fst.snd p.snd.snd.fst i).neg
  have f := p.snd.snd.snd.snd
  have v := (p.fst.snd.fst.get i).pair (i.pair ((f.fst.eq (.num 0)).branch f.snd (.num 0)))
  have u₀ := (b.pair (m.pair (y.pair (j.pair (a.snd.fst.pair t))))).thenFixed
    (d.branch v ((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0)))) g
  exact u₀.congr fun i => (entry_value (B i) (U i) (Q i) (M i) (Z i) (N i)).symm

/-! A generic delivery loop with on-demand priorities and one single-cell offer for each event. -/
theorem paid_bids {f : I → ℕ → Reserve.Event} {cost : I → ℕ → ℕ}
    (b : Paid F x (fun i => dropGrid (B i)) T) (m : Paid F x M T)
    (a : Paid F x A₁ T) (d : Paid F x D T)
    (h : Budget T) (g : ∀ i j, 1 ≤ cost i j)
    (y : ∀ i, (NR53.Tape.expense (D i) (cost i):ℝ) ≤ T i)
    (v : Paid F (fun j : I × ℕ => (x j.1,j.2))
      (fun j => f j.1 j.2) (fun j => (cost j.1 j.2:ℝ))) :
    Paid F x (fun i => deliver (priorityOf (B i) (M i)) (A₁ i) (D i) (f i)) T := by
  apply (Paid.input.pair (b.pair m)).seq
  apply NR53.Tape.amortized_fold (a:=fun i => (x i,dropGrid (B i),M i)) (ids:=D) (z:=A₁)
    (f:=fun i s j => Reserve.offer (priorityOf (B i) (M i)) s (f i j)) h g
    (Paid.input.fst.seq d) (Paid.input.fst.seq a) y
  let R := I × Inbox × ℕ
  let V := fun j : R => (cost j.1 j.2.2:ℝ)
  have p₀ : Budget V := by intro j; unfold V; exact_mod_cast g j.1 j.2.2
  have p := Paid.input (F:=F) (T:=V)
    (a:=fun j : R => ((x j.1,dropGrid (B j.1),M j.1),j.2.1,j.2.2))
  have e := (p.fst.fst.pair p.snd.snd).seq (v.pull (fun j : R => (j.1,j.2.2)))
  exact (p.fst.snd.pair (p.snd.fst.pair e)).thenFixed
    (Splice.fixed_offer Fixed.left.snd.fst.snd Fixed.left.fst Fixed.left.snd.snd.snd.snd
      Fixed.right.fst Fixed.right.snd) p₀

/-! The price of the complete first pass is a sum over the actual short list. -/
def firstInbox (a : Data F) (p : Tablet F) (q : Index) (h : Splice.Settings F)
    (y : Mem Bool) (d : Ids) :=
  deliver (priorityOf a h) Reserve.silent d (dispatchEntry a p q h y)

def costList (p : Tablet F) (q : Index) (h : Splice.Settings F) (ℓ : ℕ) (y : Mem Bool) (d : Ids) :=
  NR53.Tape.expense d (response p q h ℓ y)

set_option maxHeartbeats 950000 in
theorem paid_firstInbox (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x Q T) (m : Paid F x M T) (y : Paid F x Z T) (d : Paid F x D T)
    (g : Budget T)
    (e : ∀ i, (costList (U i) (Q i) (M i) (ℓ i) (Z i) (D i):ℝ) ≤ T i) :
    Paid F x (fun i => firstInbox (B i) (U i) (Q i) (M i) (Z i) (D i)) T := by
  let src := fun i => ((dropGrid (B i),M i),(U i,Q i),(V i,ℓ i),Z i,D i)
  let charge := fun i => response (U i) (Q i) (M i) (ℓ i) (Z i)
  apply ((b.pair m).pair ((u.pair q).pair ((r.pair w).pair (y.pair d)))).seq
  have s := Paid.input (F:=F) (T:=T) (a:=src)
  refine paid_bids (B:=B) (M:=M) (A₁:=fun _ => Reserve.silent) (cost:=charge)
    (f:=fun i => dispatchEntry (B i) (U i) (Q i) (M i) (Z i))
    s.fst.fst s.fst.snd (fixed_silent.paid _ g) s.snd.snd.snd.snd g
    (fun i j => response_pos ..) e ?_
  have p := Paid.input (F:=F) (T:=fun j : I × ℕ => (charge j.1 j.2:ℝ))
    (a:=fun j : I × ℕ => (src j.1,j.2))
  have t := p.fst.snd
  exact paid_immediate (I:=I × ℕ) (B:=fun j => B j.1) (fun j => h j.1) p.fst.fst.fst
    t.fst.fst t.snd.fst.fst t.snd.fst.snd t.fst.snd p.fst.fst.snd t.snd.snd.fst p.snd
    (fun _ => le_rfl)

/-! A saved parent is looked up through the order tree. Both the winning pin and the priority checks read single cells. -/
def savedItem (a : Data F) (p : Tablet F) (h : Splice.Settings F)
    (y : Mem Bool) (u : Inbox) (i : ℕ) : Reserve.Event :=
  let k := a.2.1 i
  (k,i,if allowed (rulesOf h) i && indirect h.1.2 y i &&
      !(blocks (priorityOf a h) (u.2 k) i)
    then decode p ((oldRead p.2.1.1.1) i) else 0)

theorem paid_savedItem (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (m : Paid F x M T) (y : Paid F x Z T) (v : Paid F x A₁ T) (j : Paid F x N T)
    (e : ∀ i, (access (U i).1.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => savedItem (B i) (U i) (M i) (Z i) (A₁ i) (N i)) T := by
  have g : Budget T := fun i => (access_budget (fun j => (U j).1.1.1) i).trans (e i)
  have a := (u.snd.fst.fst.fst.pair j).thenFixed (fixed_oldRead Fixed.left Fixed.right) g
  have k := paid_nameAt u.fst u.snd.fst.snd.snd a e
  let P₀ := Data F × Splice.Settings F × Mem Bool × Inbox × ℕ × ℕ
  have f := Fixed.var (F:=F) (X:=P₀)
  have r := f.snd.fst
  have t := f.snd.snd.snd
  have i := t.snd.fst
  have d := f.fst.snd.fst.get i
  have p := t.fst.snd.get d
  have l := Splice.fixed_priority r.fst.snd f.fst r.snd.snd.snd i
  have h := Splice.fixed_priority r.fst.snd f.fst r.snd.snd.snd p.fst
  have z := (((Splice.fixed_allowed (g₀:=fun _ => fun _ => Reserve.nil)
    r.fst.snd r.snd.snd.fst i).both (fixed_indirect r.fst.snd f.snd.snd.fst i)).both
    ((p.snd.eq (.num 0)).neg.both (l.lt h)).neg)
  exact (b.pair (m.pair (y.pair (v.pair (j.pair k))))).thenFixed
    (d.pair (i.pair (z.branch t.snd.snd (.num 0)))) g

/-! Charge the real second loop of saved-parent lookups, including blank entries and losing offers. -/
def fromNames (a : Data F) (p : Tablet F) (h : Splice.Settings F)
    (y : Mem Bool) (u : Inbox) (d : Ids) :=
  deliver (priorityOf a h) u d (savedItem a p h y u)

theorem paid_fromNames (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (m : Paid F x M T) (y : Paid F x Z T) (v : Paid F x A₁ T) (d : Paid F x D T)
    (g : Budget T) (e : ∀ i, (((D i).1 * access (U i).1.1.1:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => fromNames (B i) (U i) (M i) (Z i) (A₁ i) (D i)) T := by
  let src := fun i => ((dropGrid (B i),M i),(U i,Z i),A₁ i,D i)
  let charge := fun i (_ : ℕ) => access (U i).1.1.1
  apply ((b.pair m).pair ((u.pair y).pair (v.pair d))).seq
  have s := Paid.input (F:=F) (T:=T) (a:=src)
  refine paid_bids (B:=B) (M:=M) (A₁:=A₁) (cost:=charge)
    (f:=fun i => savedItem (B i) (U i) (M i) (Z i) (A₁ i))
    s.fst.fst s.fst.snd s.snd.snd.fst s.snd.snd.snd g (fun _ _ => ?_) ?_ ?_
  · unfold charge access;omega
  · intro i
    simpa [charge,NR53.Tape.expense] using e i
  have p := Paid.input (F:=F) (T:=fun j : I × ℕ => (charge j.1 j.2:ℝ))
    (a:=fun j : I × ℕ => (src j.1,j.2))
  have t := p.fst.snd
  exact paid_savedItem (I:=I × ℕ) (B:=fun j => B j.1) p.fst.fst.fst
    t.fst.fst p.fst.fst.snd t.fst.snd t.snd.fst p.snd (fun _ => le_rfl)

/-! One bill for the materialized incoming inbox, including the order tree used by each transfer. -/
theorem accountNames (a : Data F) (p : Tablet F) (q : Index)
    (h : Splice.Settings F) (ℓ : ℕ) (y : Mem Bool) (d : Ids) :
    d.1 * access p.1.1.1 ≤ costList p q h ℓ y d := by
  have z := Finset.sum_le_sum (s:=Finset.range d.1) (fun i _ =>
    (response_parts a p q h ℓ y (d.2 i)).1)
  simpa [costList,NR53.Tape.expense] using z

theorem paid_openingMail (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x Q T) (m : Paid F x M T) (y : Paid F x Z T) (d : Paid F x D T)
    (g : Budget T)
    (e : ∀ i, (costList (U i) (Q i) (M i) (ℓ i) (Z i) (D i):ℝ) ≤ T i) :
    Paid F x (fun i => openingMail (B i) (M i) (U i) (Q i) (Z i) (D i)) T := by
  have v := paid_firstInbox h b u r w q m y d g e
  exact paid_fromNames (B:=B) b u m y v d g (fun i =>
    (Nat.cast_le.mpr (accountNames (B i) (U i) (Q i) (M i) (ℓ i) (Z i) (D i))).trans (e i))

theorem paid_finalMail (h : ∀ i, (B i).2.2.1 = shine (ℓ i) (V i))
    (b : Paid F x (fun i => dropGrid (B i)) T) (u : Paid F x U T)
    (r : Paid F x V T) (w : Paid F x ℓ T)
    (q : Paid F x Q T) (m : Paid F x M T) (d : Paid F x D T)
    (g : Budget T)
    (e : ∀ i, (costList (U i) (Q i) (M i) (ℓ i) (fun _ => false) (D i):ℝ) ≤ T i) :
    Paid F x (fun i => finalMail (B i) (M i) (U i) (Q i) (D i)) T :=
  paid_firstInbox h b u r w q m ((Fixed.bit false).empty.paid _ g) d g e

end NR53.Reserve.Bundle
