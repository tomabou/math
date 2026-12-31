import NR53.BundleInitStart
import NR53.BundleScanTheorem
import NR53.ReservePull
import NR53.ReserveSideCost

/-! Obtain the initial rest state and the empty-side invariants of the physical loop. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {tips : Mem ℕ} {roots : Ids}

theorem Opening.at_rest (p : Opening c tips roots) :
    w.AtRest c.events c.β c.ρ c.Z 0 (Delayed.Desk.init w.afterHubs) 0 c.V c.allocated
      emptyNames c.chart c.J c.tree (shown c.directory (c.ready tips roots)) := by
  refine ⟨.zero,p.house,w.names_empty ..,p.account,?_,w.first_index c.file p.list c.events c.β⟩
  rw [w.eligible_zero]
  exact Watches.empty w _

theorem empty_organized (d : Bundle.Directory) : Organized d emptySides := by
  intro b
  have e : (sideAt emptySides b).1 = Reserve.blank.1 := by cases b <;> rfl
  rw [e]
  exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ ⟨_,h,_⟩ => (Nat.not_lt_zero _ h).elim,
    fun _ ⟨_,h,_⟩ => (Nat.not_lt_zero _ h).elim,fun _ _ ⟨_,h,_⟩ => (Nat.not_lt_zero _ h).elim⟩

theorem empty_stamps (v : Delayed.Desk F w.peel.Tops (Fin n)) :
    w.Stamps v emptySides (0,0) := by
  intro b
  rw [show pointer (0,0) b = 0 by cases b <;> rfl]
  exact Head.initial ..

/-! Canonical checkpoint for the marked tree and default tables. No unfolded execution is required as an input. -/
def Opening.beginAt (p : Opening c tips roots) : c.Place where
  N := 0
  u := Delayed.Desk.init w.afterHubs
  b := 0
  slots := c.allocated
  names := emptyNames
  s := c.ready tips roots
  ptr := (0,0)
  le := Nat.zero_le _
  rest := p.at_rest
  height := p.shape
  labels := rfl
  space := p.room
  organized := empty_organized _
  indexed := Bundle.indexed_empty
  stamps := empty_stamps _
  allocated_le := le_rfl
  support := Evolves.refl _

/-! Initial marks and all empty arrays are computed from the public archive, not from proof witnesses. -/
abbrev Packet (F : Type) := Archive F × (MemoRef × Mem ℕ) × Mem ℕ × Ids

def pack (c : w.ScanEnv) (tips : Mem ℕ) (roots : Ids) : Packet F :=
  (c.archive,(c.saved,c.pins),tips,roots)

def seedMarks (b : Packet F) : Log.Onset F :=
  ((b.1.1.2.1.1,b.1.1.2.1.2.1),b.2.2.2,b.1.2.2.1)

def seedTable (b : Packet F) : Tablet F :=
  tabletStart b.1.1.2.1.1.1 b.1.1.2.1.1.2 b.2.1.1 b.2.1.2 b.2.2.1

def seedWalker (b : Packet F) : Walker F :=
  (b.1,(((seedTable b,Log.firstMarks (seedMarks b)),emptySides),(0,0)),0)

theorem same_firstMarks {q q' : Reserve.Config F} (e : ScanSame q q')
    (J : ℕ) (g : Log.Book) (roots : Ids) (ev : Alarm.Record) :
    Log.firstMarks (((J,g),q),roots,ev) = Log.firstMarks (((J,g),q'),roots,ev) := by
  simp only [Log.firstMarks,Log.beginAt,Log.openings,Log.batch,Log.duo,Log.paint,Log.wanted,
    e.shape,e.before]
  rfl

theorem Opening.packet (p : Opening c tips roots) :
    seedWalker (c.pack tips roots) = p.beginAt.walk 0 := by
  have eq : Log.firstMarks (seedMarks (c.pack tips roots)) = Log.firstMarks (c.onset roots) :=
    same_firstMarks c.supply_ok.1 c.J c.tree roots c.events
  rw [seedWalker,eq]
  rfl

theorem fixed_seedMarks : Fixed F (seedMarks (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=Packet F)
  exact (a.fst.fst.snd.fst.fst.pair a.fst.fst.snd.fst.snd.fst).pair
    (a.snd.snd.snd.pair a.fst.snd.snd.fst)

theorem fixed_seedTable : Fixed F (seedTable (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=Packet F)
  have g := a.fst.fst.snd.fst.fst
  exact (g.pair ((Fixed.num 2).pair ((Fixed.num 0).pair (.lit 0)).empty)).pair
    ((a.snd.fst.pair (a.snd.snd.fst.pair (Fixed.num 0).empty)).pair (Reserve.fixed_clear.pair Reserve.fixed_nil))

end NR53.Front.Look.ScanEnv
