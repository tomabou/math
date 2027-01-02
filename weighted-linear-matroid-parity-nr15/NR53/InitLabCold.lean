import NR53.ActivityLook
import NR53.UncutThin

/-! Before an axis grows, all stack cells are still the original ones. The number of pops is shared by its entire current group, even when the original heights were different. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
open Finset Skew Skew.Hubs Wedge Classical Phys Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {n m k i j t : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x old : Cabinet F}
  {P : H → FamilyOut F (Fin n)} {w : Look R x P}
  {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {u u' pins : Mem ℕ} {a b : Fin n}

section

structure ColdRows (w : Look R x P) (old : Cabinet F) (u : Mem ℕ) : Prop where
  height : ∀ i : Fin n, w.guide.stage.level i ≠ 2 →
    (x.2 i.val).2.1 + u (w.guide.stage.pin i).val = (old.2 i.val).2.1
  cells : ∀ i : Fin n, w.guide.stage.level i ≠ 2 →
    (x.2 i.val).2.2 = (old.2 i.val).2.2

  pin : ∀ i : Fin n, w.guide.stage.level i ≠ 2 →
    (w.guide.stage.pin i).val =
      if u (w.guide.stage.pin i).val = 0 then old.1.1.1.1.2.1 i.val
      else ((old.2 i.val).2.2 ((x.2 i.val).2.1)).2.1

namespace ColdRows

theorem start (w : Look R x P) : ColdRows w x (fun _ => 0) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro i h
  have g : w.guide.stage.pin i = R.hub (R.ofAxis i) :=
    ite_eq_right (mt (w.guide.hot i).mpr h)
  rw [g,ite_eq_left rfl,w.state.root.data.hub]

variable (r : ColdRows w old u)
include r

theorem count (i : Fin n) (h : w.guide.stage.level i ≠ 2) :
    (old.2 i.val).2.1 - (x.2 i.val).2.1 = u (w.guide.stage.pin i).val := by
  rw [← r.height i h,Nat.add_sub_cancel_left]

theorem height_eq (i : Fin n) (h : w.guide.stage.level i ≠ 2) :
    (x.2 i.val).2.1 = (old.2 i.val).2.1 - u (w.guide.stage.pin i).val := by
  rw [← r.height i h,Nat.add_sub_cancel]

end ColdRows

end

/-! Read one original frame using the current pin and that pin's cumulative pop count. The old numerical matrix is never touched. -/
section

abbrev Access (F : Type) := Mem (Pile F) × Mem ℕ × Mem ℕ

def accessAt (old : Cabinet F) (pins u : Mem ℕ) : Access F :=
  ((thin old).2,pins,u)

def liveHeight (q : Access F) (i : ℕ) :=
  (q.1 i).2.1 - q.2.2 (q.2.1 i)

def livePile (q : Access F) (i : ℕ) : Pile F :=
  ((q.1 i).1,liveHeight q i,(q.1 i).2.2)

theorem fixed_height {q : X → Access F} {i : X → ℕ} (a : Fixed F q) (b : Fixed F i) :
    Fixed F (fun x => liveHeight (q x) (i x)) :=
  (a.fst.get b).snd.fst.dec (a.snd.snd.get (a.snd.fst.get b))

theorem fixed_pile {q : X → Access F} {i : X → ℕ} (a : Fixed F q) (b : Fixed F i) :
    Fixed F (fun x => livePile (q x) (i x)) :=
  (a.fst.get b).fst.pair ((fixed_height a b).pair (a.fst.get b).snd.snd)

namespace ColdRows
variable (r : ColdRows w old u)
include r

theorem read_height (i : Fin n) (h : w.guide.stage.level i ≠ 2)
    (e : pins i.val = (w.guide.stage.pin i).val) :
    liveHeight (accessAt old pins u) i.val = (x.2 i.val).2.1 := by
  change (old.2 i.val).2.1 - u (pins i.val) = _
  rw [e,← r.height_eq i h]

theorem read_cells (i : Fin n) (h : w.guide.stage.level i ≠ 2)
    (e : pins i.val = (w.guide.stage.pin i).val) :
    (livePile (accessAt old pins u) i.val).2 = (thinPile (x.2 i.val)).2 := by
  refine Prod.ext (r.read_height i h e) ?_
  funext j
  exact congrArg thinFrame (congrFun (r.cells i h).symm j)

theorem read_head (i : Fin n) (h : w.guide.stage.level i ≠ 2)
    (e : pins i.val = (w.guide.stage.pin i).val) :
    (Pile.top (livePile (accessAt old pins u) i.val)).2.1 = (Pile.top (x.2 i.val)).2.1 ∧
    (Pile.top (livePile (accessAt old pins u) i.val)).2.2.1 = (Pile.top (x.2 i.val)).2.2.1 := by
  rw [Pile.top,r.read_cells i h e]
  exact ⟨rfl,rfl⟩

end ColdRows

end

/-! A cold stack can only retain its height or lose exactly its current top. Neither operation rewrites the array of old frames. -/
def popIncrement (w : Look R x P) (i : Fin n) := if w.opening (w.parts.ofAxis i) then 1 else 0

def nextCount (w : Look R x P) (u : Mem ℕ) (i : Fin n) :=
  u (w.guide.stage.pin i).val + popIncrement w i

theorem old_stack (w : Look R x P) (i : Fin n) (h : w.guide.stage.level i ≠ 2) :
    (w.stored i).2 = (x.2 i.val).2 := by
  have e : ¬Save.Fused w.guide (w.guide.toHead i) :=
    fun r => h ((w.guide.stage.common i).symm.trans r.1)
  rw [stored,Save.record,ite_eq_right e,Save.update,ite_eq_right h]
  split <;> rfl

theorem opening_height (w : Look R x P) (i : Fin n) (b : w.opening (w.parts.ofAxis i)) :
    0 < (x.2 i.val).2.1 := by
  have e := w.shortening i b
  have h : 0 < (w.stored i).2.1 := ((w.peel.valid _).popped b).points.exists_at i rfl
  rw [old_stack w i (by omega)] at h
  exact h

theorem old_pop (w : Look R x P) (i : Fin n) (h : w.guide.stage.level i ≠ 2) :
    ((hopBack x).2 i.val).2.1 + popIncrement w i = (x.2 i.val).2.1 ∧
    ((hopBack x).2 i.val).2.2 = (x.2 i.val).2.2 := by
  have q : (hopBack x).2 i.val = w.peel.pile i := w.registered.pop i
  rw [q,Peel.pile,popIncrement]
  by_cases b : w.opening (w.parts.ofAxis i)
  · simp only [ite_eq_left b,Pile.pop,old_stack w i h]
    exact ⟨Nat.sub_add_cancel (opening_height w i b),trivial⟩
  simp only [ite_eq_right b,old_stack w i h,add_zero,and_self]

theorem pop_parent (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (i : Fin n) (h : v.guide.stage.level i ≠ 2) :
    w.guide.stage.pin (v.guide.stage.pin i) = w.guide.stage.pin i := by
  rw [w.cold_child v h,w.old_of_child v]

theorem inherit_count (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (i : Fin n) (h : v.guide.stage.level i ≠ 2) (u : Mem ℕ) :
    nextCount w u (v.guide.stage.pin i) = nextCount w u i := by
  have e := pop_parent w v i h
  have f : w.parts.ofAxis (v.guide.stage.pin i) = w.parts.ofAxis i := Subtype.ext e
  simp only [nextCount,popIncrement,f,e]

theorem ColdRows.next (r : ColdRows w old u)
    (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (g : ∀ i : Fin n, v.guide.stage.level i ≠ 2 → v.guide.stage.pin i = i →
      u' i.val = nextCount w u i) : ColdRows v old u' := by
  constructor
  · intro i h
    have b := mt (w.grows v i) h
    rw [g _ (by rwa [v.guide.stage.common]) (v.guide.stage.fixed i),
      inherit_count w v i h,nextCount,← r.height i b,← (old_pop w i b).1]
    omega
  · intro i h
    have b := mt (w.grows v i) h
    exact (old_pop w i b).2.trans (r.cells i b)
  intro i h
  have b := mt (w.grows v i) h
  rw [g _ (by rwa [v.guide.stage.common]) (v.guide.stage.fixed i),
    inherit_count w v i h,nextCount,popIncrement,w.cold_child v h]
  have rem := (old_pop w i b).1
  unfold popIncrement at rem
  by_cases q : w.opening (w.parts.ofAxis i)
  · rw [ite_eq_left q] at rem ⊢
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    have p : (Pile.top (w.stored i)).2.1 = (w.peel.pin i).val :=
      ((w.peel.valid _).popped q).points.head i rfl
    rw [Pile.top,old_stack w i b,r.cells i b,← rem,Nat.add_sub_cancel] at p
    exact p.symm
  rw [ite_eq_right q,add_zero] at rem ⊢
  rw [rem,← r.pin i b]
  exact congrArg Fin.val (w.peel.trivial i q).2.1

end NR53.Front.Look.ScanEnv.Initial
