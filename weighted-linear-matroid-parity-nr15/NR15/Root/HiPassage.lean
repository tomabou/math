import NR15.Root.HiWick
import NR15.Laurel.Retain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

open NR15.Ridge
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
variable {r d : ℕ}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {u v : Slip F (Fin n)} {xs ys zs : List (Slip F (Fin n))}

open NR15.Laurel
variable {g' : Replace.Packet F} {I : Set ℕ} {z z' : Refill.File F}

structure Passage (n : ℕ) (f g : Replace.Packet F) (I : Set ℕ) : Prop where
  len : f.1 = g.1
  group : ∀ l < f.1, Old.area n f l = Old.area n g l
  identical : ∀ l ∈ I, ∀ i ∈ Old.area n f l, item f l i.val = item g l i.val

namespace Passage
theorem num (e : Passage n f g I) (i : Fin n) (u : k ≤ U) :
    count f i k = count g i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    specialize ih (Nat.le_of_succ_le u)
    have w := Set.ext_iff.mp (e.group _ u) i
    by_cases m : i ∈ P k
    · rw [succ m,succ (w.mp m),ih]
    rw [equal m,equal (mt w.mpr m),ih]

theorem total (e : Passage n f g I) (i : Fin n) :
    count f i U = count g i V := (e.num i le_rfl).trans (congrArg (count g i) e.len)

theorem coupled (e : Passage n f g I) (m : k ∈ I) (q : k < U) :
    Coupled n f g k k :=
  ⟨q,q.trans_eq e.len,e.group _ q,fun i _ => e.num i q.le,e.identical k m⟩

theorem trans (e : Passage n f g I) (w : Passage n g g' I) (v : ∀ k ∈ I, k < U) :
    Passage n f g' I := by
  refine ⟨e.len.trans w.len,fun _ a => (e.group _ a).trans (w.group _ (a.trans_eq e.len)),?_⟩
  intro k m i h
  exact (e.identical k m i h).trans (w.identical k m i (e.group _ (v k m) ▸ h))

theorem apply (e : Passage n g g' (Used n f g d)) (h : Shadow n f g d) (u : Marked n g' g'.1) :
    Shadow n f g' d := by
  refine ⟨h.old,u,?_⟩
  intro k m
  obtain ⟨l,c⟩ := h.saved k m
  exact ⟨l,c.trans (e.coupled ⟨k,m,c⟩ c.right)⟩

theorem stay [NeZero n] (p : Preserved n z z' I) :
    Passage n z.tape z'.tape I := by
  refine ⟨p.count,fun k e => (p.group k e).symm,?_⟩
  intro k m i _
  have d := p.good.1 k m
  have a : (z.tape.2.1.2 k).1 = (z'.tape.2.1.2 k).1 := (p.same _ m).pin
  have b : z.tape.2.2 k i.val = z'.tape.2.2 k i.val := (p.same _ m).col i
  have c : (z'.tape.2.1.2 k).2.2.2.1 = (z.tape.2.1.2 k).2.2.2.1 :=
    p.time _ (d.trans_eq p.count.symm)
  simp only [item,a,b,c]

theorem crop (e : Crop.Slots (Function.Embedding.refl (Fin n))
    (orderTag n f) (orderTag n g)) (u : Cedar.Legal n f) (v : ∀ k ∈ I, k < U) :
    Passage n f g I := by
  refine ⟨e.length.symm,fun k a => (Set.ext (e.zone _ a)).symm,?_⟩
  intro k m i _
  have q := v k m
  obtain ⟨j,_,h⟩ := u.named k q
  have a : (g.2.1.2 k).1 = (f.2.1.2 k).1 := (e.pin _ q j h).trans h.symm
  have b : g.2.2 k i.val = f.2.2 k i.val :=
    (rectangle_in g.2.2 (q.trans_eq e.length.symm) i.isLt).symm.trans
      ((e.row _ q i).trans (rectangle_in f.2.2 q i.isLt))
  have c : (g.2.1.2 k).2.2.2.1 = (f.2.1.2 k).2.2.2.1 := e.time k q
  simp only [item,a,b,c]

end Passage
end Logbook
end NR15.Root.High
