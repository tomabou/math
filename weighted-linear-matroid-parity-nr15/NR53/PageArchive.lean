import NR53.BookDemand
import NR53.PageOrigin

/-! A page seed contains only scalar metadata, a shared contact grid, an axis snapshot, the source vector and the child links. Installing it takes a single outer cell write. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front

section
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
open Wedge Wedge.Recover Substitute Substitute.Pool Recovery.Labels
variable {n p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}

abbrev Seed (F : Type) := (ℕ × ℕ × ℕ) × Mem Card × Grid F × Mem F × Mem Pointer

def seed (n k j : ℕ) (C : Mem Card) (g : Grid F) (w : Mem F) (l : Mem Pointer) : Seed F :=
  ((n,k,j),C,g,w,l)

def storeSeed (s : Seed F) : Page F :=
  ((s.1.1,s.1.2.2,false),
    ((s.1.2.1,0),(0,0),(0,0,0),store s.2.2.1 s.1.1 s.2.2.2.1,
      fun _ => (0,false,0),fun _ => 0,fun _ => (false,0)),
    ((fun _ => 0),fun _ => 0),(0,s.2.1),fun _ => (0,0),s.2.2.2.2)

def snapshot (n : ℕ) (C : Mem Card) :=
  tab (0,false,false) n (fun i => ((C i).2.1,(C i).1.1,(C i).1.2.1))

def baseOf (n key : ℕ) (C : Mem Card) := layout n key (snapshot n C)

def costAt (n : ℕ) (C : Mem Card) (i : ℕ) :=
  let q := (C i).2.2.1
  if (C i).1.2.2 then if (C i).2.2.2.1 then q+(C n).2.2.1 else q-(C n).2.2.1 else q

def gradeAt (n : ℕ) (C : Mem Card) := tab 0 n (costAt n C)

def contactsOf (n : ℕ) (C : Mem Card) (g : Grid F) (w : Mem F) (i j : ℕ) :=
  if i = n then (store g n w) n j
  else if j = n then 0 - (store g n w) n i
  else if (C i).2.1 = (C j).2.1 then 0
  else if costAt n C i + costAt n C j = 0 then (store g n w) i j else 0

theorem parse (e : page a = storeSeed (seed n key id₀ C g w l)) :
    page (loadPage a) =
      (baseOf n key C).inner (contactsOf n C g w) (gradeAt n C) (!(C id₀).1.2.1) id₀ l := by
  have h : pending a = true := by rw [Book.pending,Book.root,Book.sheet,e];rfl
  rw [written h]
  unfold expanded partitionOf labelData grades rawInfo readCell priceAt firstSide keyOf
  unfold Book.size Book.pivot Book.sheet Book.input Book.link
  rw [e]
  rfl

end

/-! An axis archive stores exactly the owners, row bits, active child flags and formation prices. The pivot displacement is evaluated on demand. -/
section
variable {n : ℕ} {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
open Wedge Wedge.Recover Substitute Substitute.Pool Recovery.Labels
variable {p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}
variable {π σ : Fin n → ℤ} {γ : Fin n → Bool} {pin : Fin n}

section

structure Archive (R : Hubs D H) (S : Set H) (π : Fin n → ℤ) (γ : Fin n → Bool)
    (C : Mem Card) : Prop where
  owner : ∀ i : Fin n, (C i.val).2.1 = (R.hub (R.ofAxis i)).val
  real : ∀ i : Fin n, (C i.val).1.1 = true ↔ R.ofAxis i ∈ S
  row : ∀ i : Fin n, (C i.val).1.2.1 = γ i
  price : ∀ i : Fin n, costAt n C i.val = π i
  slim : Slim R γ
  tip : Function.Injective R.tip

theorem captured (C : Mem Card) (i : Fin n) : snapshot n C i.val =
    ((C i.val).2.1,(C i.val).1.1,(C i.val).1.2.1) :=
  tab_in _ _ i.isLt

namespace Archive
variable (a₀ : Archive R S π γ C)
include a₀

theorem color (key : ℕ) (i : Fin n) : (baseOf n key C).row i.val = γ i := by
  change (snapshot n C i.val).2.2 = _
  rw [captured];exact a₀.row i

theorem recorded (i : Fin n) : gradeAt n C i.val = π i := by
  rw [gradeAt,tab_in _ _ i.isLt]; exact a₀.price i

theorem ready (key : ℕ) : Ready (baseOf n key C) R S := by
  refine ⟨rfl,?_,?_,?_,a₀.tip⟩
  · intro (i : Fin n)
    change (snapshot n C i.val).1 = _
    rw [captured];exact a₀.owner i
  · intro (i : Fin n)
    change (snapshot n C i.val).2.1 = true ↔ _
    rw [captured];exact a₀.real i
  have e : (fun i : Fin n => (baseOf n key C).row i.val) = γ := funext (a₀.color key)
  exact e.symm ▸ a₀.slim

end Archive

theorem diffOwner : (R.hub (R.ofAxis i)).val = (R.hub (R.ofAxis j)).val ↔
    R.ofAxis i = R.ofAxis j :=
  ⟨fun e => by simpa [R.own] using congrArg R.ofAxis (Fin.ext e),
   fun e => congrArg (fun k => (R.hub k).val) e⟩

end

/-! Formation contacts are read at the first separation of distinct groups. Contacts internal to a group and unused gate entries can be arbitrary in the source grid. -/
namespace Archive
variable (h : Archive R S π γ C)

include h
theorem placed (a : R.NoInside D.B)
    (cell : ∀ i j, R.ofAxis i ∈ S → R.ofAxis j ∈ S → R.ofAxis i ≠ R.ofAxis j →
      γ i = true → γ j = false → (if π i + π j = 0 then g i.val j.val else 0) = D.B i j)
    (y : R.ofAxis i ∈ S) (z : R.ofAxis j ∈ S) (r : γ i = true) (s : γ j = false) :
    contactsOf n C g w i.val j.val = D.B i j := by
  rw [contactsOf,ite_eq_right i.isLt.ne,ite_eq_right j.isLt.ne,h.owner,h.owner]
  split
  · exact (a i j (diffOwner.mp ‹_›)).symm
  · rename_i m
    rw [h.price,h.price]
    simpa [store,i.isLt.ne] using cell i j y z (mt diffOwner.mpr m) r s

theorem contact (key : ℕ) (a : R.NoInside D.B) (b : Graded D.B γ Bool.not)
    (q : ∀ i, D.c i ≠ 0 → γ i = γ pin)
    (f : ∀ i, R.ofAxis i ∈ S → w i.val = D.c i)
    (cell : ∀ i j, R.ofAxis i ∈ S → R.ofAxis j ∈ S → R.ofAxis i ≠ R.ofAxis j →
      γ i = true → γ j = false → (if π i + π j = 0 then g i.val j.val else 0) = D.B i j) :
    Contact (baseOf n key C) R S (contactsOf n C g w) (!(C pin.val).1.2.1) := by
  have z (i : Fin n) (m : (!γ pin) = γ i) : D.c i = 0 := by
    by_contra t
    have v := m.trans (q i t)
    cases e : γ pin <;> simp [e] at v
  rw [h.row]
  refine ⟨fun i j e _ => a i j e,?_,?_⟩
  · rintro ((_ | _) | i) y ((_ | _) | j) s d e k <;>
      first | exact (d rfl).elim | exact (e rfl).elim | skip
    · rfl
    · exact z _ (k.trans (h.color key _))
    · change -D.c i = 0
      rw [z _ (k.symm.trans (h.color key _)),neg_zero]
    · change D.B i j = 0
      by_contra p
      have m := (h.color key i).symm.trans (k.trans ((h.color key j).trans (b i j p)))
      cases e : γ i <;> simp [e] at m
  · rintro ((_ | _) | i) y ((_ | _) | j) s d e r t _ <;>
      first | exact (d rfl).elim | exact (e rfl).elim | skip
    · exact (Bool.false_ne_true (t.symm.trans r)).elim
    · change contactsOf n C g w n j.val = D.c j
      simp [contactsOf,store,f _ s]
    · change contactsOf n C g w i.val n = -D.c i
      simp [contactsOf,store,show i.val ≠ n from i.isLt.ne,f _ y]
    exact h.placed a cell y s ((h.color key i).symm.trans r) ((h.color key j).symm.trans t)

end Archive

end

end NR53.Packing
