import NR15.Flag.FrameCost
import NR53.LevelFirst
import NR15.Run.Bill
/-! Directory-based heavy paths on the terminal physical cabinet.
Entries describe maximal stamp intervals in physical depth. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

abbrev Slot (x : Cabinet F) := Fin (Level.directory x).1
def entry (q : Slot x) := (Level.directory x).2 q.val
def top (q : Slot x) := (entry q).2.1
def bot (q : Slot x) := (entry q).2.2.1-1

variable (p : Level.Sound n x) (q r : Slot x)

include p in
theorem hub_lt : (entry q).2.2.2 < n := by
  obtain ⟨i,d,u,v⟩ := (Level.complete p).real _ q.isLt
  rw [entry,v]
  exact (Level.layers p.own p.order d).valid i (Level.big_depth p u.wide)

def hub : Fin n := ⟨_,hub_lt p q⟩
def Body := (Level.cell x (top q) (hub p q)).toFinset
def Core := (Level.cell x (bot q) (hub p q)).toFinset
def lev := Nat.log 2 #(Body p q)
def Child := top r = bot q + 1 ∧ Body p r ⊆ Core p q
def Heavy := Child p q r ∧ lev p q = lev p r
def Light := (Body p q).filter (fun i => ∀ r, Heavy p q r → i ∉ Body p r)
def black (x : Cabinet F) (S : Finset (Fin n)) := S.filter (fun i => i.val < Level.count x)

abbrev Index := Level.Index × Mem Ids × Grid ℕ × Mem ℕ
abbrev Bucket (p : Level.Sound n x) (k : ℕ) := {q : Slot x // lev p q = k}

def Ranked (p : Level.Sound n x) (k : ℕ) (s : Ids) :=
  ∃ g : Fin s.1 ≃ Bucket p k, (∀ j, s.2 j.val = (g j).val.val) ∧
    ∀ i j, i.val < j.val → bot (g j).val ≤ bot (g i).val

structure Valid (p : Level.Sound n x) (y : Index) : Prop where
  dir : y.1 = Level.directory x
  sorted : ∀ k < logFactor n + 1, Ranked p k (y.2.1 k)
  select : ∀ (q : Slot x) (i : Fin n), i ∈ Core p q → ∀ r : Slot x,
    y.2.2.1 q.val i.val = r.val + 1 ↔ Child p q r ∧ i ∈ Body p r
  zero : ∀ (q : Slot x) (i : Fin n), i ∈ Core p q →
    (y.2.2.1 q.val i.val = 0 ↔ ¬∃ r, Child p q r ∧ i ∈ Body p r)
  heavy : ∀ q r : Slot x, y.2.2.2 q.val = r.val + 1 ↔ Heavy p q r
  endPath : ∀ q : Slot x, y.2.2.2 q.val = 0 ↔ ¬∃ r, Heavy p q r

end NR15.Tier.Fold
