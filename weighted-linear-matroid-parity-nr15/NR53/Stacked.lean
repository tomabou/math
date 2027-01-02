import NR53.CabinetCharge
import NR53.PeelAll

/-! Interpret every pop directly from the written arrays. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical

section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n}
  {a t : ℕ}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable {k : H} {o : H → Prop} {d : H → Plate F n}
variable {w : Mid F} {z : Peel R (paint n w.1.1) (evalAt n w.1.1.1.2) h P o}

section

structure Registered (w : Mid F) (z : Peel R (paint n w.1.1) (evalAt n w.1.1.1.2) h P o) :
    Prop where
  root : OnRoot R w.1.1
  mark : ∀ i : Fin n, (w.2 i.val).1 = true ↔ o (R.ofAxis i)
  pile : ∀ i : Fin n, (w.2 i.val).2 = h i

namespace Registered
variable (m : Registered w z)
include m

theorem head (i : Fin n) : fromPin w.1.1.1.1 w.2 i.val = (z.pin i).val := by
  rw [fromPin,m.pile,m.root.data.hub]
  split
  next e => exact ((z.valid _).popped ((m.mark i).mp e)).points.head i rfl
  next e => exact congrArg Fin.val (z.trivial _ (mt (m.mark i).mpr e)).2.1.symm

theorem scale (i : Fin n) : scaleBack w.2 i.val = z.coeff i := by
  rw [scaleBack,m.pile]
  split
  next e => exact ((z.valid _).popped ((m.mark i).mp e)).points.coeff i rfl
  next e => exact (z.trivial _ (mt (m.mark i).mpr e)).1.symm

theorem pop (i : Fin n) : (restoreAll w).2 i.val = z.pile i := by
  simp only [restoreAll,m.root.data.length,tab_in _ _ i.isLt,popAt,m.pile,Peel.pile,m.mark]

theorem local_entry (i j : Fin n) :
    fromInside w.1.1.1.1 w.2 i.val j.val = z.K i j := by
  have e : R.hub (R.ofAxis i) = R.hub (R.ofAxis j) ↔ R.ofAxis i = R.ofAxis j :=
    ⟨fun a => by simpa only [R.own] using congrArg R.ofAxis a,congrArg _⟩
  simp only [fromInside,m.pile,m.root.data.hub,Fin.val_inj,e,m.mark]
  split
  next u =>
    rw [Peel.K,of_apply]
    split
    next g => exact ((z.valid _).popped u).points.entry _ rfl _ g.symm
    · rfl
  next u => exact ((z.trivial i u).2.2 j).symm

theorem cell (i j : Fin n) :
    undoAt w.1.1.1.1 w.2 i.val j.val = z.mat i j := by
  simp only [undoAt,m.local_entry,m.root.data.hub,m.scale,m.root.data.mat,z.mat_at,Wedge.home]

theorem row (v : Mem F) (i : Fin n) :
    undoRow w.1.1.1.1 w.2 v i.val = z.ray (plainRow n v) i := by
  rw [undoRow,m.root.data.hub,m.scale,z.ray_at];rfl

theorem source (i : Fin n) :
    (rebuilt w.1.1.1.1 w.2).2.2.2 i.val = z.family.c i := by
  have e : plainRow n w.1.1.1.1.2.2.2 = D.c := funext m.root.data.input
  simp only [rebuilt,m.root.data.length,tab_in _ _ i.isLt,m.row,e]
  rfl

theorem trial (k : ℕ) (e : k < w.1.2.1) :
    trialRow n (restoreAll w).1 k = z.ray (trialRow n w.1 k) := by
  ext i
  rw [trialRow,plainRow,restoreAll]
  simp only [m.root.data.length,rectangle_in _ e i.isLt,m.row]
  rfl

end Registered

end

/-! Every triangle of the implicit skew matrix, including the
column-column block that is never stored, has the required value. -/
namespace Registered
variable [Fintype U] (m : Registered w z)

include m

omit [Fintype U] in
theorem graded : Graded z.mat (side (small n w.1.1.1.1.1.2)) Bool.not := by
  intro i j e
  have g := (z.feasible m.root i j e).2
  unfold paint at g
  cases a : side (small n w.1.1.1.1.1.2) i <;>
    cases b : side (small n w.1.1.1.1.1.2) j <;> simp [a,b] at *

omit [Fintype U] in
theorem first (i j : Fin n) (b : i.val < w.1.1.1.1.1.2) :
    (rebuilt w.1.1.1.1 w.2).2.2.1 i.val j.val = z.mat i j := by
  simp only [rebuilt,m.root.data.length,rectangle_in _ b j.isLt,m.cell]

omit [Fintype U] in
theorem entry (i j : Fin n) :
    edge (rebuilt w.1.1.1.1 w.2) i.val j.val = z.mat i j := by
  unfold edge
  split
  · exact m.first i j (by assumption)
  split
  · rw [m.first j i (by assumption),zero_sub,z.alt.entry i j]
  · by_contra e
    have v := m.graded i j (Ne.symm e)
    simp only [rebuilt] at *
    simp [side, *] at v

omit [Fintype U] in
theorem root_next : OnRoot z.hubs (restoreAll w).1.1 := by
  obtain ⟨a,v⟩ := z.source m.root
  refine ⟨⟨m.root.data.length,m.root.data.bound,?_,m.entry,m.source,m.graded,
    ⟨decide (a = -1),?_⟩⟩,fun i j e => (z.feasible m.root i j e).1,
    fun i e => ((v i).1 e).1,?_⟩
  · intro i
    change tab 0 w.1.1.1.1.1.1 (fromPin w.1.1.1.1 w.2) i.val = _
    rw [m.root.data.length,tab_in _ _ i.isLt,m.head]; rfl
  · intro i e
    have u := ((v i).1 e).2
    change side (small n w.1.1.1.1.1.2) i = _
    unfold paint at u
    cases b : side (small n w.1.1.1.1.1.2) i <;> simp [b] at u ⊢ <;> omega
  · intro i
    change tint (w.1.1.1.2 (z.pin i)) = tint (w.1.1.1.2 i)
    rw [← m.root.same (z.pin i),z.parent,m.root.same]

omit [Fintype U] in
theorem next_loaded :
    Loaded z.hubs (paint n (restoreAll w).1.1) (evalAt n (restoreAll w).1.1.1.2)
      (fun i => (restoreAll w).2 i.val) z.parts := by
  rw [funext m.pop]
  exact z.loaded

end Registered

end

/-! Inspecting a root with arbitrary positive old branches. The
unused length value of a leaf is replaced by the horizon. -/
section
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}

def piles (n : ℕ) (x : Cabinet F) := fun i : Fin n => x.2 i.val
def leftTime (x : Cabinet F) := x.1.1.2.2.1
def contact (x : Cabinet F) := (travel (armed x)).1
def elapsed (x : Cabinet F) := (travel (armed x)).2
def hopBack (x : Cabinet F) := restoreAll (climb x)

structure Stacked (R : Hubs D H) (x : Cabinet F) (P : H → FamilyOut F (Fin n)) : Prop where
  root : OnRoot R x.1.1
  clean : NoInside R D.B
  saved : Loaded R (paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) P

structure Look (R : Hubs D H) (x : Cabinet F) (P : H → FamilyOut F (Fin n)) where
  state : Stacked R x P
  res : (startHubs R x.1.1).Resolution
  guide : Guide res
  view : Shows (contact x) guide
  prefer : Prefer guide
  pos : 0 < elapsed x
  le : elapsed x ≤ leftTime x
  safe : guide.Safe D.B D.c (evalAt n x.1.1.1.2) x.1.1.2.1
    (fun i => due (armed x) (contact x) i.val) (elapsed x)
  event : elapsed x < leftTime x →
    guide.Event D.B D.c (evalAt n x.1.1.1.2) x.1.1.2.1
      (fun i => due (armed x) (contact x) i.val) (elapsed x)

omit [DecidableEq F] [Fintype U] in
theorem Stacked.limit (q : Stacked R x P) (i : Fin n) :
    (armed x).2.2.2 i.val = limitOf (leftTime x) (piles n x i) := by
  simp only [armed,q.root.data.length,tab_in _ _ i.isLt]; rfl

theorem Stacked.inspect [Fintype H] (q : Stacked R x P) (l : 0 < leftTime x) :
    Nonempty (Look R x P) := by
  have y : OnRoot R (armed x) := ⟨q.root.data,q.root.pair,q.root.base,q.root.same⟩
  have d (i : Fin n) : 0 < (armed x).2.2.2 i.val := by
    rw [q.limit,limitOf];split <;> omega
  obtain ⟨a,g,m,f,t,b,h,e⟩ := y.travel_spec l d
  exact ⟨⟨q,a,g,m,f,t,b,((h _).mp le_rfl).2,fun u => e.resolve_left u.ne⟩⟩

namespace Look
variable (w : Look R x P)

def parts := w.guide.clusters D.B D.c D.form
def opening (b : w.guide.Heads) := Save.expires w.guide b (piles n x) (elapsed x)
def stored := Save.record w.guide x.1.1.1.1 (piles n x) (elapsed x)
def present (b : w.guide.Heads) := Save.keep w.guide b D.form P
def price := w.guide.advance (evalAt n x.1.1.1.2) (elapsed x)
def fuel := w.guide.stage.fuel (evalAt n x.1.1.1.2)
include w

theorem positive : 0 < leftTime x := w.pos.trans_le w.le

theorem step : tick x = hopBack x := ite_eq_right w.positive.ne'

omit [Fintype U] w in
theorem spent : leftTime (hopBack x) = leftTime x - elapsed x := rfl

theorem mid : OnRoot w.parts (climb x).1.1 := by
  have u := (show OnRoot R (armed x) from ⟨w.state.root.data,w.state.root.pair,
    w.state.root.base,w.state.root.same⟩).next_root w.view w.safe
  exact ⟨u.data,u.pair,u.base,u.same⟩

theorem priced : evalAt n (climb x).1.1.1.2 = w.price :=
  funext fun i => w.state.root.price_at w.view i

theorem endTime : EndTime w.guide (startHubs w.parts (climb x).1.1)
    D.B D.c (evalAt n x.1.1.1.2) x.1.1.2.1 (elapsed x) :=
  w.state.root.end_time w.view w.pos

end Look

end

end NR53.Front
