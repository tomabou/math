import GMP.Near.Pivots.Entry

/-!
# Reading a real chronological tape

Only four permanent token ranks and a three-field position mark
are retained per selected face. The tape, initial ranks and marks
remain with the caller.
-/

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)

abbrev Origin := ℕ × Array Shell.Meta × Tour.Points
abbrev Source := Origin × Axis.Tape × ℕ × ℕ × ℕ

def inspect (z : Origin × Bool × ℕ × Axis.Face) : Token :=
  let f := z.2.2.2
  let t := GMP.Contact.markAt (z.1.2.1,z.2.1,f.1)
  let r := Cords.leaves (z.1.1,Cords.sign (decide (z.2.2.1%2 = 0),f.2))
  (t,Near.Contact.ranked (z.1.2.2,r))

def inspectCode : Formula Bit inspect := by
  fixed_formula [GMP.Contact.markCode,Cords.leavesCode,Cords.signCode,Near.Contact.rankedCode]

def days (s : Source) := s.2.2.2.1
def lane (s : Source) := s.2.2.2.2
def get (s : Source) (j : ℕ) := Axis.lookup (s.2.1,s.2.2.1,j,lane s)

def rank (d : ℕ) (b : Bool) := if b then d else d+1

def original (b : Bool) (z : Source × ℕ) :=
  let j := z.2/2
  let c := Axis.lookup (z.1.2.1,z.1.2.2.1,j,lane z.1)
  let pair := if b then c.2 else c.1
  let f := if z.2%2 = 0 then pair.1 else pair.2
  let d := rank (lane z.1) b
  inspect (z.1.1,b,d,f)

def originalCode (b : Bool) : Formula Bit (original b) := by
  fixed_formula [Axis.code,inspectCode]

def length (z : Source) := 2*days z
def countCode : Formula Bit length := by fixed_formula
def empty : Token := ((0,0,false),0,0,0,0)
def collect := Fixed.both (table countCode (originalCode false) empty)
  (table countCode (originalCode true) empty)

theorem checkedCollect : Checked Bit (fun z => keep z (collect z)) :=
  Fixed.checkedBoth (checkedTable _ _ _) (checkedTable _ _ _)

def atTime (s : Source) (b : Bool) (j : ℕ) (β : Fin 2) :=
  let c := get s j
  Axis.atSide (if b then c.2 else c.1) β

theorem original_at (s : Source) (b : Bool) (j : ℕ) (β : Fin 2) :
    original b (s,Replay.slot j β) = inspect (s.1,b,rank (lane s) b,atTime s b j β) := by
  have q : Replay.slot j β / 2 = j := by unfold Replay.slot; omega
  have r : Replay.slot j β % 2 = β.val := by unfold Replay.slot; omega
  simp only [original,q,r,get,atTime,Axis.atSide,Fin.val_eq_zero_iff]

def side (r : Line × Line) (b : Bool) := if b then r.2 else r.1

structure Logged (s : Source) (r : Line × Line) : Prop where
  size : ∀ b, (side r b).size = 2*days s
  saved : ∀ b, ∀ j < days s, ∀ β, token (side r b) (Replay.slot j β) =
    inspect (s.1,b,rank (lane s) b,atTime s b j β)

theorem collect_spec : ∃ C : ℕ, ∀ s, Logged s (collect s).1 ∧
    (collect s).2 ≤ C*(days s+1) := by
  obtain ⟨A,t⟩ := both_spec (n := length)
    (P := fun s => Fixed.Exact (length s) (fun i => original false (s,i)))
    (Q := fun s => Fixed.Exact (length s) (fun i => original true (s,i)))
    (table_spec countCode (originalCode false) empty)
    (table_spec countCode (originalCode true) empty)
  refine ⟨A*2,?_⟩
  intro s
  obtain ⟨⟨l,r⟩,c⟩ := t s
  have cert (b) : Fixed.Exact (length s) (fun i => original b (s,i)) (side (collect s).1 b) :=
    by cases b; exact l; exact r
  refine ⟨⟨fun b => (cert b).size,?_⟩,?_⟩
  · intro b j hj β
    rw [token,(cert b).cell _ (Replay.slot_lt hj β),original_at]
    rfl
  rw [Nat.mul_assoc]
  exact c.trans (Nat.mul_le_mul_left A (by unfold length; omega))

theorem slot_split {i t : ℕ} (hi : i < 2*t) :
    ∃ j < t, ∃ β : Fin 2, i = Replay.slot j β :=
  ⟨i/2,by omega,⟨i%2,by omega⟩,(Nat.div_add_mod i 2).symm⟩

end GMP.Near.Pivots

/-! # From the tape to one ready rectangle -/

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Near.Replay (Ranks Path)

attribute [local irreducible] build collect

def mount (z : Source × Ranks) :=
  Cost.bind (collect z.1) fun r => build ((days z.1,z.2),r)

theorem checkedMount : Checked Bit (fun z => keep z.1 (mount z)) := by
  have mv : Move Bit (fun z : (Source × Ranks) × Line × Line =>
      (z.1.1,(days z.1.1,z.1.2),z.2)) := by unfold days; certify_cost
  exact .pipe (checkedLeft checkedCollect) (.input mv (.frame checkedBuild))

def lines (p : Bundle) := (p.2.1.1,p.2.2.1)

structure Mounted (s : Source) (r : Ranks) (p : Bundle) : Prop where
  log : Logged s (lines p)
  ready : Replay.Ready p.1
  records : Records ((days s,r),lines p) p.1.1
  hi : Sorted p.2.1.1 p.2.1.2
  lo : Sorted p.2.2.1 p.2.2.2

variable {s : Source} {r : Ranks} {p : Bundle}

theorem mounted {w} (t : Logged s w) (h : Built ((days s,r),w) p) :
    Mounted s r p := by
  have eq : lines p = w := Prod.ext h.upper h.lower
  refine ⟨eq.symm ▸ t,h.ready,?_,?_,?_⟩
  · rw [eq]
    exact h.records
  · rw [h.upper]
    exact h.upOrder
  rw [h.lower]
  exact h.loOrder

theorem mount_spec : ∃ C : ℕ, ∀ s r, let z := mount (s,r)
    Mounted s r z.1 ∧ z.2 ≤ C*(days s+1)^3 := by
  obtain ⟨A,t⟩ := collect_spec
  obtain ⟨B,u⟩ := build_spec
  refine ⟨A+B+1,?_⟩
  intro s r
  obtain ⟨l,c⟩ := t s
  obtain ⟨h,e⟩ := u ((days s,r),(collect s).1) (l.size false) (l.size true)
  have w : days s+1 ≤ (days s+1)^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < days s+1 by omega) (by decide : 1 ≤ 3)
  have := c.trans (Nat.mul_le_mul_left A w)
  dsimp only at e
  simp only [mount,Cost.bind,Nat.add_mul,Nat.one_mul]
  exact ⟨mounted l h,by omega⟩

theorem Mounted.days_eq (m : Mounted s r p) : p.1.1.1 = days s := m.records.days
theorem Mounted.top_size (m : Mounted s r p) : p.2.1.1.size = 2*days s := m.log.size false
theorem Mounted.bot_size (m : Mounted s r p) : p.2.2.1.size = 2*days s := m.log.size true

theorem Mounted.full {J : Type} {h : Path J} (m : Mounted s r p)
    (hu : Unique p.2.1.1) (hl : Unique p.2.2.1)
    (w : Replay.Walk h (days s)) (a : Replay.Captured h p.1.1) :
    Loaded h p := by
  have d := m.days_eq
  have lt : 2*days s < 2^p.1.2.1 := by
    rw [m.ready.depth]
    have b := Replay.height_lt p.1.1
    unfold Replay.width at b
    omega
  have ex : Replay.Exact h p.1 := ⟨a,m.ready,by rw [d]; exact w⟩
  refine ⟨ex,⟨m.hi,hu,by rw [m.top_size]; exact lt⟩,⟨m.lo,hl,by rw [m.bot_size]; exact lt⟩,
    by rw [d,m.top_size],by rw [d,m.bot_size],?_,?_⟩
  · rw [d]
    exact m.records.top
  rw [d]
  exact m.records.bot

end GMP.Near.Pivots
