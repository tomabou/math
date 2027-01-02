import NR53.FlexPass
import NR53.FlexWork

/-! Two-axis transfers on a rectangular board. If only one endpoint belongs to the row side, row zero can be transferred with it because no real direction refers to the source. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}

structure Alone (n : ℕ) (p : Mem ℕ) (i j : ℕ) : Prop where
  one : i ≠ 0
  two : j ≠ 0
  diff : i ≠ j
  away : ∀ k < n, k ≠ i → k ≠ j → ∀ {w} {F : Type} [Field F] {a : Ray F},
    At n p w k a → Avoid i j a

theorem Alone.symm (h : Alone n p i j) : Alone n p j i := by
  refine ⟨h.two,h.one,h.diff.symm,?_⟩
  intro k l a b w F _ u t
  obtain ⟨x,y⟩ := h.away _ l b a t
  exact ⟨x.symm,y.symm⟩

theorem Holds.away (h : Holds n m p z) (e : Alone n p i j) (x : i < span m n b)
    (y : j < span m n b) : Apart z b i j := by
  refine ⟨x.trans_le (h.room b),y.trans_le (h.room b),e.diff,?_⟩
  intro k l a d
  have t := h.charts _ _ l
  by_cases u : k < span m n b
  · exact e.away _ (u.trans_le (h.small b)) a d t
  rw [t.padding (le_of_not_gt u)]
  exact ⟨⟨a,d⟩,a,d⟩

theorem Holds.source (h : Holds n m p z) (c : Classes n p) (e : Alone n p i j)
    (x : i < span m n b) (y : ¬ j < span m n b) : Apart z b i 0 := by
  have r := x.trans_le (h.room b)
  refine ⟨r,(Nat.zero_le _).trans_lt r,e.one,?_⟩
  intro k l a d
  have t := h.charts _ _ l
  by_cases u : k < span m n b
  · have v := u.trans_le (h.small b)
    obtain ⟨α,β⟩ := e.away _ v a (by omega) t
    have f (s : ℕ) (l : p s = p k) : s ≠ 0 :=
      fun q => c.real _ v d (l.symm.trans ((congrArg p q).trans c.origin))
    exact ⟨⟨α.1,f _ t.members.1⟩,β.1,f _ t.members.2⟩
  rw [t.padding (le_of_not_gt u)]
  exact ⟨⟨a,d⟩,a,d⟩

def free (F : Type) [Field F] (t : ℕ) (b : Bool) (w i j : ℕ) : Command F :=
  if i < w then releasePair F t b i (if j < w then j else 0)
  else if j < w then releasePair F t b j 0 else idleAt F t b

theorem free_neutral : Neutral (free F t b w i j) := by
  unfold free;split_ifs <;> simp [Neutral,releasePair,plain,idleAt,tag,word]

theorem free_safe (h : Holds n m p z) (c : Classes n p) (e : Alone n p i j) :
    Admits z (free F t b (span m n b) i j) := by
  unfold free;split_ifs with x y z'
  · exact free_ok (h.away e x y)
  · exact free_ok (h.source c e x y)
  · exact free_ok (h.source c e.symm z' x)
  · exact idle_valid h.nonempty

theorem free_clears (v : k < w) (l : k = i ∨ k = j) :
    Clears (free F t b w i j) b k := by
  unfold free;split_ifs with x y <;>
    simp [Clears,releasePair,idleAt,plain,word,dir,tag,first,second] <;> omega

theorem free_info : time (free F t b w i j) = t ∧ dir (free F t b w i j) = b ∧
    (tag (free F t b w i j) = 4 ∨ (tag (free F t b w i j) = 1 ∧ (i < w ∨ j < w))) := by
  unfold free;split_ifs <;>
    simp [releasePair,idleAt,plain,word,time,dir,tag] <;> omega

/-! A full transfer uses the members of a single large part on the selected side. A pivot outside the row rectangle needs no row transfer. -/
def mask (w : ℕ) (p : Mem ℕ) (r : ℕ) : Mem Bool :=
  tab false w (fun i => decide (p i = r))

theorem mask_iff : mask w p r i = true ↔ i < w ∧ p i = r := by
  by_cases e : i < w <;> simp [mask,tab,e]

theorem Holds.access (h : Holds n m p z) (x : i < width z b)
    (e : mask (span m n b) p r i = false) :
    mask (span m n b) p r (side z b i).1.1 = false ∧
    mask (span m n b) p r (side z b i).1.2 = false := by
  have l := h.charts _ _ x
  by_cases a : i < span m n b
  · have q : p i ≠ r := fun y => Bool.false_ne_true (e.symm.trans (mask_iff.mpr ⟨a,y⟩))
    simp only [Bool.eq_false_iff,ne_eq,mask_iff,l.members.1,l.members.2,q,and_false,not_false_eq_true,and_self]
  rw [l.padding (le_of_not_gt a)]
  exact ⟨e,e⟩

theorem Holds.bulk (h : Holds n m p z) (x : r < span m n b)
    (e : Large n p r) (c : p r = r) : Single z b r (mask (span m n b) p r) := by
  refine ⟨x.trans_le (h.room b),?_,fun _ a y => h.access a y⟩
  intro i a y
  have l := (mask_iff.mp y).2
  have v := (h.charts _ _ a).clustered ((large_congr (l.trans c.symm)).mpr e)
  rw [l] at v
  exact v

def wholePart (F : Type) [Field F] (t : ℕ) (b o : Bool) (w : ℕ) (p : Mem ℕ) (r : ℕ) :=
  if r < w then send F t b o r (mask w p r) else idleAt F t b

theorem part_neutral : Neutral (wholePart F t b o w p r) := by
  unfold wholePart;split <;> simp [Neutral,send,idleAt,plain,word,tag]

theorem part_safe (h : Holds n m p z) (e : Large n p r) (c : p r = r) :
    Admits z (wholePart F t b o (span m n b) p r) := by
  unfold wholePart
  split
  next x => exact send_ok (h.bulk x e c)
  exact idle_valid h.nonempty

theorem part_clears (x : i < w) (l : p i = r) (y : r < w) :
    Clears (wholePart F t b o w p r) b i := by
  rw [wholePart,ite_eq_left y]
  exact ⟨rfl,Or.inl ⟨rfl,mask_iff.mpr ⟨x,l⟩⟩⟩

theorem part_info {q : Command F} (e : q = wholePart F t b o w p r) :
    time q = t ∧ dir q = b ∧ (tag q = 4 ∨
      (tag q = 0 ∧ family q = o ∧ first q = r ∧ marks q = mask w p r ∧ r < w)) := by
  subst q;unfold wholePart
  split
  next l => exact ⟨rfl,rfl,Or.inr ⟨rfl,rfl,rfl,rfl,l⟩⟩
  exact ⟨rfl,rfl,Or.inl rfl⟩

/-! A class of size at least three has a row axis. To retain an old pivot during an opening it suffices that its child is large and contains all the parent's rows. The tests use the two linear histograms. -/
def Wooded (n m : ℕ) (p : Mem ℕ) :=
  ∀ i < n, Large n p i → ∃ j < m, p j = p i

def Retains (n m : ℕ) (p u : Mem ℕ) (r : ℕ) :=
  p r = r ∧ Large n p r ∧ ∀ j < m, u j = r → p j = r

def Bulk (n m : ℕ) (p u : Mem ℕ) (up : Bool) (r : ℕ) : Prop :=
  if up then p r = r ∧ Large n p r ∧ u r ≠ r
  else u r = r ∧ Large n u r ∧ ¬Retains n m p u r

def Detach (n m : ℕ) (p u : Mem ℕ) (up : Bool) (r : ℕ) :=
  p r = r ∧ ¬Large n p r ∧ Large n u r ∧ (up = true ∨ Retains n m p u (u r))

def basisOf (p u : Mem ℕ) (up : Bool) := if up then p else u

theorem Retains.unique (h : Retains n m p u r) (l : m ≤ n) (e : Refines n p u)
    (v : Wooded n m p) (x : i < n) (y : u i = r) (a : Large n p i) : p i = r := by
  obtain ⟨j,z,s⟩ := v _ x a
  exact s.symm.trans (h.2.2 j z (by rw [← e j (z.trans_le l),s,e _ x,y]))

theorem Bulk.large (h : Bulk n m p u o i) :
    basisOf p u o i = i ∧ Large n (basisOf p u o) i := by
  cases o <;> exact ⟨h.1,h.2.1⟩

theorem Detach.excludes (h : Detach n m p u o i) :
    ¬Bulk n m p u o i := by
  cases o
  · intro a
    have l : Retains n m p u (u i) := h.2.2.2.resolve_left Bool.false_ne_true
    exact a.2.2 (by simpa only [a.1] using l)
  exact fun a => h.2.1 a.2.1

abbrev Charts := (Mem ℕ × Mem ℕ) × Summary × Summary

def tables (n m : ℕ) (p u : Mem ℕ) : Charts := ((p,u),tally m p n,tally m u n)

def keep (x : Charts) (r : ℕ) :=
  decide (x.1.1 r = r) && decide (2 < (x.2.1 r).1) &&
    decide ((x.2.1 r).2.1 = (x.2.2 r).2.1)

def sendAt (x : Charts) (up : Bool) (r : ℕ) :=
  if up then decide (x.1.1 r = r) && decide (2 < (x.2.1 r).1) && !decide (x.1.2 r = r)
  else decide (x.1.2 r = r) && decide (2 < (x.2.2 r).1) && !keep x r

def freeAt (x : Charts) (up : Bool) (r : ℕ) :=
  decide (x.1.1 r = r) && !decide (2 < (x.2.1 r).1) && decide (2 < (x.2.2 (x.1.2 r)).1) &&
    (up || keep x (x.1.2 r))

def otherAt (x : Charts) (r : ℕ) := (x.2.1 r).2.2

end NR53.Held.Online.Flex
