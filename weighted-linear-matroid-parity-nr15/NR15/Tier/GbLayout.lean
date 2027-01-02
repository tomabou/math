import NR15.Tier.FfArea
import NR53.InitLabPeriodTickets

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}


def mark (u : Supply F) (t : ℕ) (a : Fin n) := (run u t).1 a.val
def payline (u : Supply F) (t : ℕ) (a : Fin n) := (run u t).2.1 a.val
def slot (u : Supply F) (t : ℕ) (a : Fin n) := (run u t).2.2.1 a.val
def color (u : Supply F) (a : Fin n) := u.2.1 a.val
def voice (u : Supply F) (a : Fin n) := signs (color u) a
def cell (u : Supply F) (t : ℕ) (a : Fin n) := {b : Fin n | mark u t b = a.val}
def leaders (u : Supply F) (t : ℕ) (L : Set (Fin n)) :=
  {a : Fin n | a ∈ L ∧ mark u t a = a.val}

structure Layout (u : Supply F) (t : ℕ) (part : Rescan.Period.Partition n) : Prop where
  labels : ∀ i : Fin n, mark u t i = (part.pin i).val
  slender : part.Slender (color u)

theorem Layout.zone (q : Layout u t part) (i : Fin n) : cell u t i = part.area i := by
  ext j
  simp [cell,Rescan.Period.Partition.area,q.labels,Fin.val_inj]

theorem Layout.names (q : Layout u t part) (L : Set (Fin n)) :
    leaders u t L = centers part.pin L := by
  ext j
  simp [leaders,centers,q.labels,Fin.val_inj]

theorem Layout.fixed (q : Layout u t part) (e : b ∈ cell u t a) : a ∈ cell u t a := by
  rw [q.zone] at e ⊢
  change part.pin b = a at e
  subst a
  exact part.fixed _

def Whole (u : Supply F) (t : ℕ) (L : Set (Fin n)) :=
  ∀ a ∈ L, ∀ b, mark u t a = mark u t b → b ∈ L

theorem Whole.contained (c : Whole u t L) (e : a ∈ leaders u t L) : cell u t a ⊆ L :=
  fun i h => c a e.1 i (e.2.trans (Eq.symm h))

theorem Whole.fiber (c : Whole u t L) (q : Layout u t part) (a : Fin n) :
    part.pin a ∈ L ↔ a ∈ L := by
  have v : mark u t (part.pin a) = mark u t a := by rw [q.labels,q.labels,part.fixed]
  exact ⟨fun d => c _ d _ v,fun d => c _ d _ v.symm⟩

theorem Whole.union (c : Whole u t L) (q : Whole u t D) : Whole u t (L ∪ D) := by
  rintro a (l|d) b e
  · exact Or.inl (c a l b e)
  · exact Or.inr (q a d b e)

def Away (u : Supply F) (t p : ℕ) (L : Set (Fin n)) :=
  t ≤ p ∧ ∀ i, t ≤ i → i < p → ∀ a ∈ L,
    active u i a.val ≠ true ∧ pivot u i ≠ a.val

namespace Away

theorem refl : Away u p p L := ⟨le_rfl,by intros;omega⟩

theorem shrink (m : Away u t p L) (h : D ⊆ L) : Away u t p D :=
  ⟨m.1,fun i t p a e => m.2 i t p a (h e)⟩

theorem trans {s : ℕ} (m : Away u t p L) (q : Away u p s L) : Away u t s L := by
  refine ⟨m.1.trans q.1,?_⟩
  intro i a b k h
  by_cases y : i < p
  · exact m.2 i a y k h
  · exact q.2 i (not_lt.mp y) b k h

theorem of_span {Z : Set (Fin n)} (e : t ≤ p)
    (q : (orderTag n u.1.2).Span t p Z) (s : Disjoint Z L) : Away u t p L := by
  refine ⟨e,?_⟩
  intro i b d a z
  refine ⟨fun h => Set.disjoint_left.mp s (q.inside _ b d a h) z,?_⟩
  obtain ⟨j,y,h⟩ := q.active _ b d
  intro v
  exact Set.disjoint_left.mp s (q.inside _ b d j h) ((show j = a from Fin.ext (Eq.trans y.symm v)) ▸ z)

theorem keep (m : Away u t p L) (h : Plan n u) (e : a ∈ L) :
    mark u p a = mark u t a ∧ payline u p a = payline u t a ∧ slot u p a = slot u t a := by
  have ep := m.1
  induction p, ep using Nat.le_induction with
  | base => exact ⟨rfl,rfl,rfl⟩
  | succ p d ih =>
    obtain ⟨z,y,w⟩ := ih ⟨d,fun i l r => m.2 _ l (Nat.lt_succ_of_lt r)⟩
    obtain ⟨f,v⟩ := m.2 p d (Nat.lt_succ_self _) _ e
    refine ⟨(h.next a).trans ((ite_eq_right f).trans z),?_,?_⟩
    · have g : a.val < u.1.1 := by rw [h.width];exact a.isLt
      simp only [payline,run_next,put,prices,tab_in _ _ g,ite_eq_right f]
      exact y
    · rw [slot,run_next];simp only [put,store_other _ _ v.symm];exact w

theorem steady (m : Away u t p L) (h : Plan n u) (e : a ∈ L)
    (c : cell u t a ⊆ L) : cell u p a = cell u t a := by
  ext b
  constructor
  · intro r
    have ep := m.1
    induction p, ep using Nat.le_induction with
    | base => exact r
    | succ p d ih =>
      obtain ⟨_,v⟩ := m.2 p d (Nat.lt_succ_self _) _ e
      apply ih ⟨d,fun i l r => m.2 _ l (Nat.lt_succ_of_lt r)⟩
      change (run u (p+1)).1 b.val = a.val at r
      rw [h.next] at r
      split at r
      · exact (v r).elim
      · exact r
  · intro r
    exact (m.keep h (c r)).1.trans r

theorem headings (m : Away u t p L) (h : Plan n u) :
    leaders u p L = leaders u t L := by
  ext a
  exact and_congr_right fun e => by rw [(m.keep h e).1]

theorem whole (m : Away u t p L) (h : Plan n u) (q : Layout u t part) (v : Whole u t L) :
    Whole u p L := by
  intro a r b e
  have f := (v.fiber q a).mpr r
  have g : part.pin a ∈ leaders u t L := ⟨f,(q.labels _).trans (congrArg Fin.val (part.fixed _))⟩
  apply v.contained g
  rw [← m.steady h f (v.contained g)]
  exact e.symm.trans ((m.keep h r).1.trans (q.labels a))

end Away
end NR53.Recovery.Mid.Fir

