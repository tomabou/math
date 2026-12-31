import NR53.TieLabRaiseRun
import NR53.RestitchSerial

/-! Record only the pivot comparison and the stable rank updates needed to combine independent sweeps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Glue
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open Refill Restitch Packing
variable {F : Type} [Field F] [DecidableEq F] {n m a b c d k l o j₀ : ℕ}
  {x y : Refill.File F} {κ κ' : Replace.Packet F}
  {R : Fin m → Fin n → Prop} {e : Fin m ↪ Fin n}
  {i j : Fin m} {u v : Fin n} {π : Fin n → ℤ}
  {r : ℕ → Fin m → ℕ} {s : ℕ → Fin n → ℕ}
  {L : Set (Fin n)}

def tests (x : Refill.File F) (m : ℕ) (r : ℕ → Fin m → ℕ) (o : ℕ) :=
  ∀ j : Fin m, (x.flags o).1 = j.val → ∀ i : Fin m, Selected x m o i →
    x.price m o i = x.price m o j → x.vectors o i.val ≠ 0 →
    Restitch.extent x m i o ≤ Restitch.extent x m j o ∧ (Restitch.extent x m i o = Restitch.extent x m j o →
      (favored x m i o → favored x m j o) ∧ (¬ favored x m j o → r o i ≤ r o j))

structure Rank (x : Refill.File F) (m : ℕ) (r : ℕ → Fin m → ℕ) : Prop where
  inject : ∀ o ≤ x.count, Function.Injective (r o)
  same : ∀ o < x.count, ∀ i j, (LateAt x m o i ↔ LateAt x m o j) →
    r o i < r o j → r (o+1) i < r (o+1) j
  later : ∀ o < x.count, ∀ i j, ¬ LateAt x m o i → LateAt x m o j →
    r (o+1) i < r (o+1) j

theorem rank (t : Restitch.Ordering x m r) : Rank x m r :=
  ⟨t.inj,t.same,t.later⟩

theorem Rank.finish (t : Rank x m r) (best : ∀ o < x.count, tests x m r o) :
    Restitch.Ordering x m r :=
  ⟨t.inject,t.same,t.later,best⟩

def unused (x : Refill.File F) (i : Fin m) (a : ℕ) :=
  ∀ k < a, ¬ Selected x m k i

structure Step (x y : Refill.File F) (R : Fin m → Fin n → Prop) (a b : ℕ) : Prop where
  old : a < x.count
  next : b < y.count
  cover : ∀ i, Selected x m a i → ∃ u, R i u
  onto : ∀ u, Selected y n b u → ∃ i, R i u
  mask : ∀ i u, R i u → (Selected x m a i ↔ Selected y n b u)
  pivot : ∃ i u, R i u ∧ (x.flags a).1 = i.val ∧ (y.flags b).1 = u.val
  duration : (x.flags a).2.2.2.1 = (y.flags b).2.2.2.1
  vector : ∀ i u, R i u → x.vectors a i.val = y.vectors b u.val

/-! A partial bijection of active axes preserves support size, pivot incidence, and the two-neighbor test. -/
section

def Unique (R : Fin m → Fin n → Prop) :=
  ∀ ⦃i j : Fin m⦄ ⦃u v : Fin n⦄, R i u → R j v → (i = j ↔ u = v)

namespace Step
variable (w : Step x y R a b) (t : Unique R)
include w t

theorem pin (z : R i u) : (x.flags a).1 = i.val ↔ (y.flags b).1 = u.val := by
  obtain ⟨j,v,d,g,h⟩ := w.pivot
  rw [g,h,Fin.val_inj,Fin.val_inj,t d z]

theorem wide (z : R i u) :
    IndexStack.wide i {j | Selected x m a j} ↔
      IndexStack.wide u {v | Selected y n b v} := by
  constructor
  · rintro ⟨j,k,h,g,l,p,q⟩
    obtain ⟨v,d⟩ := w.cover j h
    obtain ⟨s,f⟩ := w.cover k g
    exact ⟨v,s,(w.mask _ _ d).mp h,(w.mask _ _ f).mp g,
      mt (t d z).mpr l,mt (t f z).mpr p,mt (t d f).mpr q⟩
  rintro ⟨v,s,h,g,l,p,q⟩
  obtain ⟨j,d⟩ := w.onto v h
  obtain ⟨k,f⟩ := w.onto s g
  exact ⟨j,k,(w.mask _ _ d).mpr h,(w.mask _ _ f).mpr g,
    mt (t d z).mp l,mt (t f z).mp p,mt (t d f).mp q⟩

theorem size :
    {i | Selected x m a i}.ncard = {u | Selected y n b u}.ncard := by
  let X := {i | Selected x m a i}
  let Y := {u | Selected y n b u}
  choose f hf using fun i : X => w.cover i.val i.property
  let g : X → Y := fun i => ⟨f i,(w.mask _ _ (hf i)).mp i.property⟩
  have j : Function.Injective g := fun i j h =>
    Subtype.ext ((t (hf i) (hf j)).mpr (congrArg Subtype.val h))
  have v : Function.Surjective g := by
    intro u
    obtain ⟨i,h⟩ := w.onto u.val u.property
    let z : X := ⟨i,(w.mask _ _ h).mpr u.property⟩
    exact ⟨z,Subtype.ext ((t (hf z) h).mp rfl)⟩
  exact Nat.card_congr (Equiv.ofBijective g ⟨j,v⟩)

end Step

end

/-! An untouched axis retains its fee, width and the initial relative order among untouched axes. -/
namespace unused
variable (h : unused x i a)

include h

theorem prior (b : k ≤ a) : unused x i k :=
  fun _ t => h _ (t.trans_le b)

theorem held : Restitch.extent x m i a = 2 ∧ ¬ favored x m i a ∧
    x.price m a i = x.table.2 i.val := by
  induction a with
  | zero => exact ⟨rfl,id,rfl⟩
  | succ a ih =>
    have z := h _ (Nat.lt_succ_self a)
    rw [Restitch.extent,favored,ite_eq_right z,ite_eq_right z,File.price,Refill.skipped z]
    exact ih (h.prior (Nat.le_succ a))

theorem early (g : Rank x m r) (d : unused x j a) (l : a ≤ x.count)
    (p : r 0 i < r 0 j) : r a i < r a j := by
  induction a with
  | zero => exact p
  | succ a ih =>
    have e := Nat.le_succ a
    refine g.same a l i j (iff_of_false ?_ ?_)
      (ih (h.prior e) (d.prior e) (Nat.le_of_succ_le l))
    · exact fun z => h a (Nat.lt_succ_self _) z.1
    exact fun z => d a (Nat.lt_succ_self _) z.1

end unused

/-! Describe a stable late-axis partition and read the next leaf price. -/
theorem Rank.next (g : Rank x m r) (h : k < x.count) (i j : Fin m) :
    r (k+1) i < r (k+1) j ↔
      (¬ LateAt x m k i ∧ LateAt x m k j) ∨
      ((LateAt x m k i ↔ LateAt x m k j) ∧ r k i < r k j) := by
  constructor
  · intro w
    by_cases t : LateAt x m k i ↔ LateAt x m k j
    · refine Or.inr ⟨t,?_⟩
      rcases lt_trichotomy (r k i) (r k j) with a|a|a
      · exact a
      · exact False.elim (w.ne (congrArg (r (k+1)) (g.inject k h.le a)))
      exact False.elim (w.not_ge (g.same k h _ _ t.symm a).le)
    have z : ¬ (¬ LateAt x m k j ∧ LateAt x m k i) :=
      fun y => w.not_ge (g.later k h _ _ y.1 y.2).le
    exact Or.inl (by tauto)
  rintro (⟨a,b⟩|⟨t,p⟩)
  · exact g.later k h _ _ a b
  exact g.same k h _ _ t p

def Match (x y : Refill.File F) (i : Fin m) (u : Fin n) (a b : ℕ) :=
  Restitch.extent x m i a = Restitch.extent y n u b ∧
    (favored x m i a ↔ favored y n u b) ∧ x.price m a i = y.price n b u

theorem price_next (x : Refill.File F) (a : ℕ) (i : Fin m) :
    x.price m (a+1) i =
      if Selected x m a i then
        if (x.flags a).1 = i.val then x.price m a i + (x.flags a).2.2.2.1
        else x.price m a i - (x.flags a).2.2.2.1
      else x.price m a i := by
  by_cases u : Selected x m a i
  · rw [ite_eq_left u]
    have v : (x.flags a).2.2.2.2 i.val = true := u
    change (x.write i.val a (x.cell i.val a)).2.1 = _
    simp only [File.write,v,ite_true,decide_eq_true_eq,eq_comm (a:=i.val),File.price]
  rw [ite_eq_right u,File.price,skipped u]
  rfl

/-! Matching records keep prices, widths, priority flags and relative ranks synchronized. -/
section

def Sync (x y : Refill.File F) (R : Fin m → Fin n → Prop)
    (r : ℕ → Fin m → ℕ) (s : ℕ → Fin n → ℕ) (a b : ℕ) :=
  (∀ ⦃i u⦄, R i u → Match x y i u a b) ∧
    ∀ ⦃i j u v⦄, R i u → R j v → r a i < r a j → s b u < s b v

namespace Step
variable (w : Step x y R a b) (t : Unique R)
include w t

theorem matching (z : R i u) (h : Match x y i u a b) :
    Match x y i u (a+1) (b+1) := by
  obtain ⟨x₀,y₀,p⟩ := h
  unfold Match
  rw [Restitch.extent,Restitch.extent,favored,favored,price_next,price_next]
  simp only [w.mask _ _ z,w.pin t z,w.size t,w.wide t z,w.duration,x₀,y₀,p,and_self,iff_self]

theorem late (z : R i u) (h : Match x y i u a b) :
    LateAt x m a i ↔ LateAt y n b u := by
  rw [LateAt,LateAt,w.mask _ _ z,w.size t,h.1]

theorem progress (p : Rank x m r) (q : Rank y n s)
    (h : Sync x y R r s a b) :
    Sync x y R r s (a+1) (b+1) := by
  refine ⟨fun _ _ z => w.matching t z (h.1 z),?_⟩
  intro i j u v z g l
  rw [q.next w.next,← w.late t z (h.1 z),← w.late t g (h.1 g)]
  rcases (p.next w.old _ _).mp l with k|⟨d,b⟩
  · exact Or.inl k
  exact Or.inr ⟨d,h.2 z g b⟩

end Step

end

end NR53.Branched.Rescan.Renew.Glue
