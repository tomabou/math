import NR15.Flag.ZoneRange
import NR15.Flag.CapePay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}


def high (p : Level.Sound n x) (q : Slot x) := (head p q).exists.choose
theorem high_spec (p : Level.Sound n x) (q : Slot x) :
    root p (high p q) ∧ under p (high p q) q := (head p q).exists.choose_spec
theorem high_eq (u : root p q) (v : under p q r) : high p r = q :=
  (head p r).unique (high_spec p r) ⟨u,v⟩

theorem rank_small (h : n ≤ N) (p : Level.Sound n x) (q : Slot x) :
    rank p q < Zone.step N := by
  have a : lev p q ≤ N :=
    (Nat.log_le_self 2 _).trans ((card_le_univ _).trans
      ((Fintype.card_fin _).trans_le h))
  have b : shade p q ≤ N :=
    (Nat.log_le_self 2 _).trans ((card_le_univ _).trans
      ((Fintype.card_fin _).trans_le h))
  unfold rank Zone.step
  omega

def extentCount (x : Cabinet F) := (Level.directory x).1
theorem pos_small (p : Level.Sound n x) (q : Slot x) : pos p q < extentCount x := by
  have a := card_le_univ (cone p q)
  rw [count] at a
  exact a.trans_eq (Fintype.card_fin _)

def roomAt (D b j : ℕ) := b*D+j
def reservation (D k u i : ℕ) := roomAt D (roomAt D k u) i
def duration (D N : ℕ) := reservation D (Zone.step N) 0 0
def slotNo (p : Level.Sound n x) (q : Slot x) :=
  reservation (extentCount x) (rank p q) (high p q).val (pos p q)

theorem ahead (a : b < k) (w : f < d) :
    roomAt d b f < roomAt d k l := by
  have e := Nat.mul_le_mul_right d a
  rw [Nat.succ_mul] at e
  unfold roomAt
  omega

theorem by_level (a : rank p q < k) :
    slotNo p q < reservation (extentCount x) k f l :=
  ahead (ahead a (high p q).isLt) (pos_small p q)

theorem duration_gt (h : n ≤ N) (p : Level.Sound n x) (q : Slot x) :
    slotNo p q < duration (extentCount x) N := by_level (rank_small h p q)

theorem serial_unique (h : roomAt d b f = roomAt d k l) (y : f < d) (z : l < d) :
    b=k ∧ f=l := by
  have e : b=k := by
    rcases lt_trichotomy b k with a|a|a
    · exact ((ahead a y (l:=l)).ne h).elim
    · exact a
    exact ((ahead a z (l:=f)).ne h.symm).elim
  subst k
  exact ⟨rfl,Nat.add_left_cancel h⟩

theorem unique_slot : Function.Injective (slotNo p) := by
  intro q r e
  obtain ⟨h,v⟩ := serial_unique e (pos_small p q) (pos_small p r)
  have g : high p q = high p r :=
    Fin.ext (serial_unique h (high p q).isLt (high p r).isLt).2
  have a := (high_spec p q).2
  rw [g] at a
  exact a.equal_time (high_spec p r).2 v

theorem enter (u : Child p q r) : slotNo p r < slotNo p q := by
  rcases (within_rank u.sub).lt_or_eq with l|l
  · exact by_level l
  have e : line p q r := ⟨u,l.symm⟩
  have y := high_spec p q
  unfold slotNo reservation roomAt
  rw [high_eq y.1 (y.2.trans e.under),l,e.next]
  exact Nat.lt_succ_self _

structure Clock (p : Level.Sound n x) (t : Slot x → ℕ) (b : ℕ) : Prop where
  unique : Function.Injective t
  limit : ∀ q, t q < b
  earlier : ∀ {q r}, Child p q r → t r < t q

theorem birth (h : n ≤ N) (p : Level.Sound n x) :
    Clock p (slotNo p) (duration (extentCount x) N) :=
  ⟨unique_slot,duration_gt h p,fun y => enter y⟩

end NR15.Flag.Aux.Ridge
