import NR53.ReserveDirectory
import NR53.ReserveMates
import NR53.ReserveHubs
import NR53.ReservePull
import NR53.DelayedContacts

/-! Select the earliest group by its stored activation time. Every list item is accounted for by the same sweep used for contacts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}

def age (x : Data F) (r : Dir) (k j : ℕ) := (header x r k (j-1)).2.1
def winner (x : Data F) (r : Dir) (k : ℕ) (d : Ids) :=
  (sweep d (age x r k)).1.2 - 1

theorem select_best (p : ∀ j, occurs d j → f j ≠ 0) (h : occurs d i) :
    occurs d (sweep d f).1.2 ∧
      ∀ j, occurs d j → f (sweep d f).1.2 ≤ f j := by
  have s : Best (sweep d f) f := sweep_best
  have b := s.least _ (sweep_occurs.mpr ⟨h,p _ h⟩)
  obtain ⟨c,e⟩ := s.found b.1.ne'
  exact ⟨(sweep_occurs.mp c).1,fun j u => e.le.trans
    (s.least _ (sweep_occurs.mpr ⟨u,p _ u⟩)).2⟩

namespace Tracks
variable (r : Tracks R r₀ M k) (h : InputOK R x₀)
include r h

theorem age_of (a : Fin n) :
    age x₀ r₀ k (a.val+1) = (M (R.ofAxis a)).time := by
  rw [age,Nat.add_sub_cancel,r.get h];rfl

theorem choice (w : Delayed.Sheet E M) (m₀ : Mates D L a d)
    (l : ∀ g, Hubs.hit M (R.collect M L a) g → (M g).live) :
    ∃ b : Fin n, winner x₀ r₀ k d = b.val ∧ R.Keeps M L a (R.ofAxis b) := by
  have e (j : ℕ) (v : occurs d j) : age x₀ r₀ k j ≠ 0 := by
    obtain ⟨b,rfl⟩ := m₀.sound _ v
    rw [r.age_of h]
    exact Nat.ne_of_gt (l _ (m₀.test.mpr ⟨b,v,rfl⟩))
  obtain ⟨v,g⟩ := select_best e m₀.here
  obtain ⟨b,u⟩ := m₀.sound _ v
  rw [u] at v g
  refine ⟨b,by rw [winner,u,Nat.add_sub_cancel],m₀.test.mpr ⟨b,v,rfl⟩,?_⟩
  intro j t
  obtain ⟨i,z,f⟩ := m₀.test.mp t
  have q := g _ z
  rw [r.age_of h,r.age_of h] at q
  rw [w.pin_eq (l:=R.ofAxis i) f]
  exact q

end Tracks

end

/-! Convert the support predicate of the abstract union into the membership test of the union forest. The tape need not be sorted or deduplicated. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}

theorem Mates.inside (m₀ : Mates D L a d) (w : Delayed.Sheet E M)
    {s : Fin d.1 → Fin n} (e : ∀ i, d.2 i.val = (s i).val+1) :
    Union.inside (R.leader M) (partList R s) g₀ = true ↔
      Hubs.hit M (R.collect M L a) g₀ := by
  rw [m₀.test]
  simp only [Union.inside,List.any_eq_true,partList,List.mem_ofFn,
    beq_iff_eq,occurs_ofFn e]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,p⟩;exact ⟨s i,⟨i,rfl⟩,(same_name w).mp p⟩
  · rintro ⟨_,⟨i,rfl⟩,p⟩;exact ⟨_,⟨i,rfl⟩,(same_name w).mpr p⟩

def weld (x : Data F) (r : Dir) (k j : ℕ) (d : Ids) :=
  retitle r (Union.many r.1 k (x.2.1 j) (hubs x d)) (keyAt x r k j)

theorem Tracks.weld_ok (r : Tracks R r₀ M k) (h : InputOK R x₀)
    (w : Delayed.Sheet E M) (m₀ : Mates D L a d)
    (v : (M (R.ofAxis b)).live) (u : Hubs.hit M (R.collect M L a) (R.ofAxis b)) :
    Tracks R (weld x₀ r₀ k b.val d) (Hubs.merge M (R.ofAxis b) (R.collect M L a)) k := by
  obtain ⟨s,e⟩ := m₀.numbered
  have q : R.leader (Hubs.merge M (R.ofAxis b) (R.collect M L a)) =
      Union.contract (R.leader M) (R.ofAxis b) (partList R s) := by
    funext g
    simp only [leader_merge,Union.contract,m₀.inside w e]
  rw [weld,r.name h,h.hub,part_tape h e]
  apply r.combine w v u
  rw [q]
  exact r.tree.many r.height _ _

end

/-! Detect whether two passive names differ with one scalar test per occurrence. A nonzero correction also triggers the singleton promotion. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}

def different (x : Data F) (r : Dir) (k p j : ℕ) : ℕ :=
  if (header x r k (j-1)).1 = p then 0 else 1

def multiple (x : Data F) (r : Dir) (k p : ℕ) (d : Ids) : Bool :=
  !decide ((sweep d (different x r k p)).1.1 = 0)

theorem present : (sweep d f).1.1 ≠ 0 ↔ ∃ j, occurs d j ∧ f j ≠ 0 := by
  constructor
  · exact fun u => ⟨_,sweep_occurs.mp (sweep_best.found u).1⟩
  · rintro ⟨j,h⟩;exact (sweep_best.least _ (sweep_occurs.mpr h)).1.ne'

theorem Tracks.different_ok (r : Tracks R r₀ M k) (h : InputOK R x₀) (a b : Fin n) :
    different x₀ r₀ k (R.label M a).val (b.val+1) ≠ 0 ↔ R.label M b ≠ R.label M a := by
  rw [different,Nat.add_sub_cancel,r.get h]
  simp [title,Fin.val_inj,label]

theorem Tracks.multiple_ok (r : Tracks R r₀ M k) (h : InputOK R x₀)
    (m₀ : Mates D L a d) :
    multiple x₀ r₀ k (R.label M a).val d = true ↔ R.conflict M L a := by
  simp only [multiple,Bool.not_eq_true',decide_eq_false_iff_not,present]
  constructor
  · rintro ⟨j,t,u⟩
    obtain ⟨b,rfl⟩ := m₀.sound j t
    have v := (r.different_ok h a b).mp u
    exact ⟨b,((m₀.contacts _).mp t).resolve_left (fun e => v (congrArg (R.label M) e)),v⟩
  · rintro ⟨j,t,u⟩
    exact ⟨_,(m₀.contacts j).mpr (.inr t),(r.different_ok h a j).mpr u⟩

theorem Current.nonzero (c : Current R p L σ) (g : Delayed.Frame E M L σ)
    (v : R.permits M a) (e : stamp p j = (M (R.ofAxis a)).time) :
    (adjust p a.val j (R.label M a).val).2.2 ≠ 0 ↔ (M (R.ofAxis a)).entry a ≠ 0 := by
  have z := c.denom g v e
  rw [c.parent_line g a v.1 e] at z
  simp only [adjust,ne_eq,div_eq_zero_iff,z,or_false,c.parent_line g a v.1 e]

/-! Execution of the final union at a candidate. Both its condition and the retained name come from ordinary scalar probes. -/
def promote (x : Data F) (r : Dir) (k : ℕ) (u : Stick F) (d : Ids) : Bool :=
  multiple x r k u.2.1 d || !decide (u.2.2 = 0)

def settle (x : Data F) (r : Dir) (k : ℕ) (u : Stick F) (d : Ids) : Dir :=
  if promote x r k u d then weld x r k (winner x r k d) d else r

theorem Tracks.settles (r : Tracks R r₀ M k) (h : InputOK R x₀)
    (w : Delayed.Sheet E M) (m₀ : Mates D L a d)
    (l : ∀ g, Hubs.hit M (R.collect M L a) g → (M g).live)
    (y : u.2.1 = (R.label M a).val) (f : u.2.2 ≠ 0 ↔ (M (R.ofAxis a)).entry a ≠ 0) :
    ∃ g, R.Keeps M L a g ∧ Tracks R (settle x₀ r₀ k u d) (Delayed.finish R M L a g) k := by
  obtain ⟨b,e,v⟩ := r.choice h w m₀ l
  have m : promote x₀ r₀ k u d = true ↔ trigger R M L a := by
    simp only [promote,Bool.or_eq_true,y,r.multiple_ok h m₀,Bool.not_eq_true',
      decide_eq_false_iff_not,f,trigger]
  refine ⟨_,v,?_⟩
  simp only [settle,Delayed.finish,m,e]
  split
  · exact r.weld_ok h w m₀ (l _ v.1) v.1
  · exact r

theorem Tracks.adjusted (r : Tracks R r₀ M k) (c : Current R p L σ)
    (g : Delayed.Frame E M L σ) (v : R.permits M a)
    (s : ¬Pressure D R M L σ a) (h : ¬L.used a) (f : Fresh L σ t)
    (e : stamp p j = (M (R.ofAxis a)).time)
    (b : Covers D q L a (R.ray M a)) :
    let z := adjust p a.val j (R.label M a).val
    let G := L.add a (R.ray M a)
    ∃ l, R.Keeps M G a l ∧ Tracks R
      (settle p.1 r₀ k z (neighbors p q z a.val)) (Delayed.finish R M G a l) k := by
  have y := E.source _ (g.issue v s)
  have m := c.mates (c.corrected g v e) b y h
  exact r.settles c.data g.toSheet m (fun _ l => (g.partner v s h f l).1)
    rfl (c.nonzero g v e)

end

end NR53.Reserve
