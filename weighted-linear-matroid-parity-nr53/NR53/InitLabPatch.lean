import NR53.TournamentPaid
import NR53.ReserveSweep
import NR53.InitLabCold
import NR53.ExpiryPivot
import NR53.ChangeLookPassive
import NR53.GatePaintDuo
import NR53.ExpiryTreeProgram
import NR53.AlarmFront
import NR53.RackCosts
import NR53.SkylarkProgram
import NR53.RackInit

/-! When all active priorities are at least t, the multiplicity saved at the root gives the exact number expiring at t. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
section
open Finset PriorityTree
variable {F X : Type} [Field F] [DecidableEq F]
  {n m j k i t : ℕ} {B : PriorityTree.Board} {f g : Mem ℕ}
namespace Draw

def due (n t : ℕ) (f : Mem ℕ) := equalAt f (support n f) t
def Ready (n t : ℕ) (f : Mem ℕ) := ∀ i ∈ support n f, t ≤ f i
def amount (n t : ℕ) (B : Board) :=
  let a := PriorityTree.top n B
  if PriorityTree.key a = t then PriorityTree.ties a else 0

theorem due_at : i ∈ due n t f ↔ i < n ∧ f i ≠ 0 ∧ f i = t := by
  simp only [due,equalAt,support,mem_filter,mem_range,and_assoc]

theorem erased (n i : ℕ) (f : Mem ℕ) :
    support n (store f i 0) = (support n f).erase i := by
  ext j
  by_cases e : j = i
  · simp [e,support]
  simp [support,e,store]

theorem removed (n t i : ℕ) (f : Mem ℕ) :
    due n t (store f i 0) = (due n t f).erase i := by
  ext j
  by_cases e : j = i
  · simp [due_at,e]
  simp [due_at,e,store]

theorem Ready.erase (h : Ready n t f) (i : ℕ) : Ready n t (store f i 0) := by
  intro j e
  rw [erased] at e
  obtain ⟨q,p⟩ := mem_erase.mp e
  rw [store_other _ _ q]
  exact h j p

theorem head_due (r : Valid n f B) (h : Ready n t f) (a : (due n t f).Nonempty) :
    PriorityTree.key (PriorityTree.top n B) = t ∧ PriorityTree.winner (PriorityTree.top n B) ∈ due n t f := by
  obtain ⟨i,l⟩ := a
  obtain ⟨e,w⟩ := mem_filter.mp l
  have b := r.shows.order i e
  have q := r.shows.pick b.1
  have z := le_antisymm (b.2.1.trans_eq w) ((h _ q.1).trans_eq q.2.1)
  exact ⟨z,mem_filter.mpr ⟨q.1,q.2.1.trans z⟩⟩

theorem amount_eq (r : Valid n f B) (h : Ready n t f) :
    amount n t B = (due n t f).card := by
  let a := PriorityTree.top n B
  by_cases l : PriorityTree.key a = t
  · change (if PriorityTree.key a = t then PriorityTree.ties a else 0) = _
    rw [ite_eq_left l,r.shows.multiple,l]
    rfl
  have e : due n t f = ∅ := eq_empty_of_forall_notMem
    (fun i g => l (head_due r h ⟨i,g⟩).1)
  exact (ite_eq_right l).trans (by rw [e,card_empty])

/-! Each step removes one minimum on a private, persistent version of the tree, writing exactly one output slot. The input tree remains available during the transition. -/
abbrev Partial := Board × Ids
abbrev Ticket := (ℕ × ℕ) × Board

def remove (n : ℕ) (d : Partial) : Partial :=
  let i := PriorityTree.winner (PriorityTree.top n d.1)
  (update n d.1 i 0,pushId i d.2)

def run (n : ℕ) (B : Board) := NR53.scan (B,(0,fun _ => 0)) (fun _ => remove n)

def take (v : Ticket) :=
  (run v.1.1 v.2 (amount v.1.1 v.1.2 v.2)).2

theorem run_inv (r : Valid n f B) (h : Ready n t f) (a : k ≤ (due n t f).card) :
    let d := run n B k
    d.2.1 = k ∧ ∃ g, Valid n g d.1 ∧ Ready n t g ∧
      (due n t g).card + k = (due n t f).card ∧
      (∀ j, j ∈ due n t f ↔ j ∈ due n t g ∨ Reserve.occurs d.2 j) := by
  induction k with
  | zero =>
    refine ⟨rfl,f,r,h,rfl,?_⟩
    intro j
    simp [run,NR53.scan,Reserve.occurs]
  | succ k ih =>
    obtain ⟨z,g,v,e,b,q⟩ := ih (Nat.le_of_succ_le a)
    let d := run n B k
    let i := PriorityTree.winner (PriorityTree.top n d.1)
    have u : i ∈ due n t g := (head_due v e (card_pos.mp (by omega))).2
    have p : i < n := (due_at.mp u).1
    have lm : (remove n d).2.1 = k+1 := congrArg Nat.succ z
    refine ⟨lm,store g i 0,v.set p 0,e.erase i,?_,?_⟩
    · rw [removed,card_erase_of_mem u]
      omega
    intro j
    change j ∈ due n t f ↔ j ∈ due n t (store g i 0) ∨ Reserve.occurs (pushId i d.2) j
    rw [removed,mem_erase,Reserve.occurs_push,q]
    by_cases s : j = i
    · subst j
      simp [u]
    simp [s,Ne.symm s,d]

theorem take_spec (r : Valid n f B) (h : Ready n t f) :
    let d := take ((n,t),B)
    d.1 = (due n t f).card ∧ (∀ j, j ∈ due n t f ↔ Reserve.occurs d j) := by
  obtain ⟨a,g,_,_,b,q⟩ := run_inv r h (le_refl (due n t f).card)
  have e : due n t g = ∅ := card_eq_zero.mp (by omega)
  simp only [take,amount_eq r h]
  exact ⟨a,fun j => by simpa only [e,notMem_empty,false_or] using q j⟩

/-! A single extraction charges the choice of the winning address, the replacement path and the output write. -/
abbrev Body := (Ticket × ℕ) × Partial

theorem fixed_push (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun x : Ids × ℕ => pushId x.2 x.1) := by
  have u := Fixed.var (F:=F) (X:=Ids × ℕ)
  exact (u.fst.fst.inc (.num 1)).pair (u.fst.snd.put u.fst.fst u.snd)

theorem paid_remove (F : Type) [Field F] [DecidableEq F] :
    Paid F id (fun v : Body => remove v.1.1.1.1 v.2)
      (fun v => (logFactor v.1.1.1.1:ℝ)) := by
  let T := fun v : Body => (logFactor v.1.1.1.1:ℝ)
  have h : Budget T := fun v => Nat.one_le_cast.mpr (logFactor_pos _)
  have z := Fixed.var (F:=F) (X:=Body)
  have p := (PriorityTree.paid_top z.fst.fst.fst.fst z.snd.fst id h
    (fun _ => le_rfl)).fst.fst.snd
  have u := Paid.input (F:=F) (a:=id (α:=Body)) (T:=T)
  have a := u.fst.fst.fst.fst.pair (u.snd.fst.pair p)
  have q := Fixed.var (F:=F) (X:=ℕ × Board × ℕ)
  have b := a.seq (PriorityTree.paid_update q.fst q.snd.fst q.snd.snd (.num 0)
    _ h (fun _ => le_rfl))
  exact b.pair ((u.snd.snd.pair p).thenFixed (fixed_push F) h)

/-! The enumeration takes logarithmic work per distinct incident root, including the case of no roots. -/
def required (v : Ticket) := amount v.1.1 v.1.2 v.2
def fee (v : Ticket) := (required v+1)*logFactor v.1.1

theorem fixed_pick (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun y : Item × ℕ =>
      if PriorityTree.key y.1 = y.2 then PriorityTree.ties y.1 else 0) := by
  have u := Fixed.var (F:=F) (X:=Item × ℕ)
  exact Fixed.by_test (u.fst.fst.fst.fst.eq u.snd) u.fst.fst.snd (.num 0)

theorem paid_take (F : Type) [Field F] [DecidableEq F] :
    Paid F id take (fun v => (fee v:ℝ)) := by
  let T := fun v : Ticket => (fee v:ℝ)
  let U := fun v : Ticket => (logFactor v.1.1:ℝ)
  have a : Budget U := fun v => Nat.one_le_cast.mpr (logFactor_pos _)
  have l : ∀ v, U v ≤ T v := fun _ => Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h : Budget T := a.grow l
  have u := Fixed.var (F:=F) (X:=Ticket)
  have r := PriorityTree.paid_top u.fst.fst u.snd id h l
  have b : Paid F id required T :=
    (r.pair (u.fst.snd.paid id h)).thenFixed (fixed_pick F) h
  let y := fun v : Ticket => run v.1.1 v.2
  suffices Paid F id (fun v => y v (required v)) T from this.snd
  refine Paid.loop (s:=y) (n:=required) h a 1 ?_ b ?_ ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    unfold T U
    exact_mod_cast (show required i * logFactor i.1.1 ≤ fee i from
      Nat.mul_le_mul_right _ (Nat.le_succ _))
  · exact (u.snd.pair ((Fixed.num 0).pair (Fixed.num 0).empty)).paid id h
  exact (paid_remove F).pull (fun j : NR53.Tick required => ((j.1,j.2.val),y j.1 j.2.val))

theorem take_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F Ticket Ids) (C : ℕ), ∀ v,
      (p.run v).1 = take v ∧ (p.run v).2 ≤ C*fee v := by
  obtain ⟨p,C,g⟩ := paid_take F
  refine ⟨p,C,fun v => ⟨(g v).1,?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*(fee v:ℝ) from (g v).2)

end Draw
end

/-! The absolute expiration of a shrinking root is stored once. Other cold roots store their constant length, and a zero key marks an inactive deadline. -/
section
open Finset Skew Skew.Hubs Wedge Classical Phys Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {n m k i j t : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x old : Cabinet F}
  {P : H → FamilyOut F (Fin n)} {w : Look R x P}
  {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {u u' pins : Mem ℕ} {a b : Fin n}

section

abbrev Calendar := (ℕ × Mem ℕ) × Mem (ℕ × ℕ) × PriorityTree.Board

def remaining (t : ℕ) (e : ℕ × ℕ) := if e.1 = 0 then e.2 else e.1 - t

def encode (t level len : ℕ) : ℕ × ℕ :=
  if level = 2 then (0,0) else
  if level = 1 ∧ 0 < len then (t+len,0) else (0,len)

def rootEntry (w : Look R x P) (t : ℕ) (i : Fin n) : ℕ × ℕ :=
  if w.guide.stage.pin i = i then encode t (w.guide.stage.level i) (x.2 i.val).1 else (0,0)

def dates (z : Calendar) (i : ℕ) := (z.2.1 i).1

structure InDate (w : Look R x P) (old : Cabinet F) (z : Calendar) : Prop where
  cold : ColdRows w old z.1.2
  roots : ∀ i : Fin n, z.2.1 i.val = rootEntry w z.1.1 i
  valid : PriorityTree.Valid n (dates z) z.2.2

theorem decode_entry (t l b : ℕ) (h : l ≠ 2) : remaining t (encode t l b) = b := by
  unfold remaining encode
  split_ifs <;> simp_all

theorem group_len (w : Look R x P) (i : Fin n) (h : w.guide.stage.level i ≠ 2) :
    (x.2 i.val).1 = (x.2 (w.guide.stage.pin i).val).1 := by
  have g : w.guide.stage.pin i = R.hub (R.ofAxis i) :=
    ite_eq_right (mt (w.guide.hot i).mpr h)
  rw [g]
  exact (w.state.saved (R.ofAxis i)).size i rfl

namespace InDate
variable {z : Calendar} (r : InDate w old z)
include r

theorem live (i : Fin n) (h : w.guide.stage.level i ≠ 2) :
    remaining z.1.1 (z.2.1 (w.guide.stage.pin i).val) = (x.2 i.val).1 := by
  rw [r.roots,rootEntry,ite_eq_left (w.guide.stage.fixed i),w.guide.stage.common,
    decode_entry _ _ _ h,group_len w i h]

theorem key (i : Fin n) :
    dates z i.val = if w.shorteningPin i then z.1.1+(x.2 i.val).1 else 0 := by
  rw [dates,r.roots]
  unfold rootEntry encode shorteningPin piles
  split_ifs <;> simp_all

theorem present (i : Fin n) :
    i.val ∈ PriorityTree.support n (dates z) ↔ w.shorteningPin i := by
  rw [PriorityTree.support,mem_filter,mem_range,r.key,and_iff_right i.isLt]
  by_cases q : w.shorteningPin i
  · have g : 0 < (x.2 i.val).1 := q.2.2
    simp [q,g.ne']
  simp [q]

end InDate

end

/-! Before a stop, every positive key is at least the absolute event time. Equality singles out exactly the opening roots. -/
namespace InDate
variable {z : Calendar} (r : InDate w old z)

include r

theorem ready : Draw.Ready n (z.1.1+elapsed x) (dates z) := by
  intro i a
  let j : Fin n := ⟨i,mem_range.mp (mem_filter.mp a).1⟩
  have e := (r.present j).mp a
  have t : elapsed x ≤ Front.due (armed x) (contact x) j.val := w.safe.1 j
  rw [w.delay_of_pin e] at t
  exact (Nat.add_le_add_left t z.1.1).trans_eq
    ((r.key j).trans (ite_eq_left e)).symm

theorem is_open (i : Fin n) :
    i.val ∈ Draw.due n (z.1.1+elapsed x) (dates z) ↔ i ∈ w.openingRoots := by
  rw [Draw.due,PriorityTree.equalAt,mem_filter,r.present i,r.key,openingRoots,
    mem_filter,and_iff_right (mem_univ _),← w.flags,w.flagged]
  by_cases h : w.shorteningPin i
  · rw [ite_eq_left h]
    have u : 0 < (x.2 i.val).1 := h.2.2
    simp only [h,true_and,Nat.add_right_inj,h.1,h.2.1,endsAt,piles,u,and_true]
  rw [iff_false_intro h,false_and]
  exact iff_of_false id (fun e => h ⟨e.1.1,e.2,e.1.2.1⟩)

theorem due_roots :
    Draw.due n (z.1.1+elapsed x) (dates z) = w.openingRoots.image Fin.val := by
  ext i
  constructor
  · intro h
    let j : Fin n := ⟨i,(Draw.due_at.mp h).1⟩
    exact mem_image.mpr ⟨j,(r.is_open j).mp h,rfl⟩
  intro h
  obtain ⟨j,e,rfl⟩ := mem_image.mp h
  exact (r.is_open j).mpr e

theorem how_many :
    Draw.amount n (z.1.1+elapsed x) z.2.2 = w.openingRoots.card := by
  rw [Draw.amount_eq r.valid r.ready,r.due_roots,card_image_of_injective _ Fin.val_injective]

end InDate

/-! Enumerating opening roots charges each returned root once and includes the logarithmic cost of checking whether any root is due. -/
abbrev QueryIn := ℕ × ℕ × Calendar

def query (v : QueryIn) : Draw.Ticket :=
  ((v.1,v.2.2.1.1+v.2.1),v.2.2.2.2)

def rootsAt (v : QueryIn) := Draw.take (query v)

theorem InDate.listed {z : Calendar} (r : InDate w old z) :
    let d := rootsAt (n,elapsed x,z)
    OrderTree.Log.Listed d w.openingRoots ∧ d.1 = w.openingRoots.card := by
  obtain ⟨e,h⟩ := Draw.take_spec r.valid r.ready
  refine ⟨fun i => (r.is_open i).symm.trans (h i.val),?_⟩
  exact e.trans (by rw [r.due_roots,card_image_of_injective _ Fin.val_injective])

def readCode (p : Code F Draw.Ticket Ids) : Code F QueryIn Ids :=
  let z : Code F QueryIn Calendar := .seq .snd .snd
  let q := ((z.seq (.seq .fst .fst)).pair (.seq .snd .fst)).seq .inc
  (.pair (.pair .fst q) (z.seq (.seq .snd .snd)) : Code F QueryIn Draw.Ticket).seq p

theorem read_run (p : Code F Draw.Ticket Ids) (v : QueryIn) :
    (readCode p).run v = ((p.run (query v)).1,1+(p.run (query v)).2) := by
  rfl

/-! The earliest pending expiration is capped by the remaining horizon. This computation uses only the root of the certified heap and scalar arithmetic. -/
section
open Phys.Uncut.Timeline.Track

def nextTime (v : QueryIn) : ℕ :=
  timer v.1 v.2.2.1.1 v.2.1 v.2.2.2.2

theorem InDate.earliest {z : Calendar} (r : InDate w old z) :
    nextTime (n,leftTime x,z) = Alarm.deadline (armed x) := by
  let k := PriorityTree.key (PriorityTree.top n z.2.2)
  have p := r.valid.shows
  have a : waitFor z.1.1 (leftTime x) k ≤ leftTime x := by
    unfold waitFor
    split <;> omega
  change waitFor z.1.1 (leftTime x) k =
    leastTime (leftTime x) x.1.1.1.1.1.1 (Front.due (armed x) (contact x))
  rw [w.state.root.data.length]
  apply le_antisymm
  · apply (least_iff ..).mpr
    refine ⟨a,?_⟩
    intro i u
    let j : Fin n := ⟨i,u⟩
    by_cases b : w.shorteningPin j
    · have d := (r.present j).mpr b
      have m : k ≤ z.1.1+(piles n x j).1 :=
        (p.order _ d).2.1.trans_eq ((r.key j).trans (ite_eq_left b))
      change _ ≤ Front.due (armed x) (contact x) j.val
      rw [w.delay_of_pin b,waitFor,ite_eq_right (show k ≠ 0 from (p.order _ d).1.ne')]
      omega
    exact a.trans_eq (w.delay_of_other b).symm
  have y := (least_iff (leftTime x) n (Front.due (armed x) (contact x)) _).mp (le_refl _)
  by_cases e : k = 0
  · rw [waitFor,ite_eq_left e]
    exact y.1
  obtain ⟨f,u,_⟩ := p.pick (Nat.pos_of_ne_zero e)
  let j : Fin n := ⟨_,mem_range.mp (mem_filter.mp f).1⟩
  have l := (r.present j).mp f
  have b : k = z.1.1+(piles n x j).1 := u.symm.trans ((r.key j).trans (ite_eq_left l))
  rw [waitFor,ite_eq_right e]
  refine le_min y.1 ((y.2 j.val j.isLt).trans ?_)
  rw [w.delay_of_pin l,b,Nat.add_sub_cancel_left]

theorem deadline_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F QueryIn ℕ) (C : ℕ), ∀ v,
      (p.run v).1 = nextTime v ∧ (p.run v).2 ≤ C*logFactor v.1 := by
  let T := fun v : QueryIn => (logFactor v.1:ℝ)
  have h : Budget T := fun _ => Nat.one_le_cast.mpr (logFactor_pos _)
  have x := Fixed.var (F:=F) (X:=QueryIn)
  have b := x.snd.snd
  have a := PriorityTree.paid_top x.fst b.snd.snd id h (fun _ => le_rfl)
  have t : Paid F id nextTime T :=
    (((b.fst.fst.pair x.snd.fst).paid id h).pair a.fst.fst.fst).thenFixed (fixed_wait F) h
  obtain ⟨p,C,e⟩ := t
  refine ⟨p,C,fun v => ⟨(e v).1,?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*(logFactor v.1:ℝ) from (e v).2)

end

/-! Point replacements suffice for the clock table. The changed entries also supply all repairs to the priority tree. -/
section
open Reserve Reserve.Strand OrderTree
open Phys.Uncut.Timeline.Track
variable {z : Calendar} {A A' : PriceIndex} {d roots : Ids}
  {I : Type*} {T : I → ℝ} {r : I → X}

abbrev EntryMap := Mem (ℕ × ℕ)
abbrev EntryValue := (ℕ × ℕ) × ℕ

def priorities (u : EntryMap) (i : ℕ) := (u i).1

def repair (n : ℕ) (b : PriorityTree.Board) (d : Ids) (a : EntryMap) :=
  setDates ((n,b),shortDates d (priorities a))

def change (n t : ℕ) (z : Calendar) (d : Ids) (f : ℕ → EntryValue) : Calendar :=
  let a := overWrite z.2.1 (fun i => (f i).1) d
  let u := overWrite z.1.2 (fun i => (f i).2) d
  ((t,u),a,repair n z.2.2 d a)

theorem changes (n t : ℕ) (z : Calendar) (d : Ids) (f : ℕ → EntryValue) (i : ℕ) :
    let q := change n t z d f
    (q.2.1 i,q.1.2 i) = if Reserve.occurs d i then f i else (z.2.1 i,z.1.2 i) := by
  simp only [change,overWrite_read]
  split <;> rfl

theorem repair_valid (v : PriorityTree.Valid n (dates z) z.2.2)
    (h : SparseKeys.Bounded n d) (f : ℕ → EntryValue) (t : ℕ) :
    let y := change n t z d f
    PriorityTree.Valid n (dates y) y.2.2 := by
  let q := change n t z d f
  have b : Held.Online.Flex.covered n (dates z) (dates q) d := by
    refine ⟨h,fun i l => ?_⟩
    have e : Reserve.occurs d i := by
      by_contra g
      have j := changes n t z d f i
      rw [ite_eq_right g] at j
      exact l (congrArg (fun a => a.1.1) j.symm)
    obtain ⟨j,u,e⟩ := e
    exact mem_image.mpr ⟨j,mem_range.mpr u,e⟩
  exact date_set v b

end

end

end NR53.Front.Look.ScanEnv.Initial
