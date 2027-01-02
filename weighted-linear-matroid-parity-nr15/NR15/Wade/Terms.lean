import NR15.Wade.Recover

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Wade

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}
  {u v : Fin n → Fin n → F} {u' v' : Fin m → Fin m → F}
  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}

structure Match (e : Fin m ↪ Fin n) (x y : Cabinet F) (a b : ℕ) (j : Fin m) : Prop where
  pos : a < depth x (e j).val
  owner : j ∈ Level.cell y b j
  left : Level.cell x a (e j) = e '' Level.cell y b j
  deep : ∀ i ∈ Level.cell y b j, b < depth y i.val
  merge : Together e x y a b (Level.cell y b j)
  price : ∀ i ∈ Level.cell y b j, Slice.wage x (a+1) (e i).val = Slice.wage y (b+1) i.val

theorem scalar (c : Arbor x B a j L E v') (hi : i ∈ L) :
    Slice.scalar x a i.val = E.scalar i := by
  obtain ⟨h,g,o⟩ := c.piles
  have t := o i hi
  rw [Slice.scalar,Slice.pileAt,Pile.slice_agrees]
  have l : 0 < (past x a i).2.1 := (g.exists_at i hi).trans_eq t.height.symm
  exact (t.coeff l).trans (g.coeff i hi)

namespace Match
variable (c : Match e x y a b j)
include c

theorem old (m : i ∈ Level.cell y b j) : e i ∈ Level.cell x a (e j) := by
  rw [c.left]; exact ⟨i,m,rfl⟩

theorem sizes (m : i ∈ Level.cell y b j) :
    a + depth y i.val = b + depth x (e i).val := by
  have l := (c.merge i m).size
  rw [Level.past_depth,Level.past_depth] at l
  have := c.deep i m
  omega

theorem next (m : i ∈ Level.cell y b j) :
    Spans e (label x (e i).val (a+1)) (label y i.val (b+1)) := by
  have l : 0 < (past y b i).2.1 := by rw [Level.past_depth]; exact Nat.sub_pos_of_lt (c.deep i m)
  rw [← Level.next_label,← Level.next_label]
  exact ((c.merge i m).last l).1

theorem copies (m : i ∈ Level.cell y b j) :
    Slice.scalar x a (e i).val = Slice.scalar y b i.val := by
  have l : 0 < (past y b i).2.1 := by rw [Level.past_depth]; exact Nat.sub_pos_of_lt (c.deep i m)
  rw [Slice.scalar,Slice.scalar,Slice.pileAt,Slice.pileAt,Pile.slice_agrees,Pile.slice_agrees]
  exact ((c.merge i m).last l).2

theorem trial (m : i ∈ Level.cell y b j) :
    Slice.trial x a (e i).val = Slice.trial y b i.val := by
  simp only [Slice.trial,(c.old m).2,m.2,c.copies m,Fin.val_inj,Fin.val_inj,e.injective.eq_iff]

end Match

end NR15.Wade
