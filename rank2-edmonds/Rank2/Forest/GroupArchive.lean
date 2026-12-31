import Rank2.Forest.GroupRead
import Rank2.Forest.Examine
import Rank2.Forest.Absorbed

/-! Finding unabsorbed records in a single traversal. The owner and
target of a saved route are represented by their current root labels.
There is no scan of the archive for an individual receiving tree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Archive
open Internal

variable {m p : ℕ} {O Y : Memory m p}

abbrev Items (a : Archive O) := Σ i, ↥(a.routes i)

abbrev Advice (a : Archive O) (H : Tracks O Y) := ∀ j, Option (a.External H j)

def rootID (Y : Memory m p) (j : Y.nodes) := (Y.forest.tree j).root.val

theorem id_injective (Y : Memory m p) : Function.Injective (rootID Y) := by
  intro i j he
  have hu : (Y.forest.tree i).root = (Y.forest.tree j).root := Fin.ext he
  exact Y.cover.unique (Y.forest.tree i).mem (hu.symm ▸ (Y.forest.tree j).mem)

def neq {A : Wire} (i j : ℕ) : Code A Flag :=
  .cond (.le (.number i) (.number j))
    (.cond (.le (.number j) (.number i)) (.flag false) (.flag true)) (.flag true)

def tail (a : Archive O) (H : Tracks O Y) (i : Items a) := H.whereAt i.1

def escapes (a : Archive O) (H : Tracks O Y) (i : Items a) : Prop :=
  H.whereAt i.2.val ≠ H.whereAt i.1

def check {A : Wire} (a : Archive O) (H : Tracks O Y) (i : Items a) : Code A Flag :=
  neq (rootID Y (H.whereAt i.2.val)) (rootID Y (H.whereAt i.1))

def adviceAt (a : Archive O) (H : Tracks O Y) (j : Y.nodes) :
    Option (Items a) → Option (a.External H j)
  | none => none
  | some i =>
    if h : H.whereAt i.1 = j ∧ H.whereAt i.2.val ≠ j then
      some ⟨i.1,i.2,h.1,h.2⟩
    else none

def itemKey (a : Archive O) (i : Items a) :=
  m*rootID O i.1 + rootID O i.2.val

def outgoing {A : Wire} (a : Archive O) (H : Tracks O Y) : Select A (Advice a H) :=
  (GroupWrite.along (serial a.itemKey) m (fun i => .addr (a.tail H i)) (a.check H)).bind fun v =>
    .label (fun j => a.adviceAt H j (v j))

variable {a : Archive O} {H : Tracks O Y} {j : Y.nodes} {i : Items a}

theorem exhausted {t : Option (Items a)}
    (ht : GroupWrite.Found (a.tail H) (a.escapes H) j t)
    (he : a.adviceAt H j t = none) : a.Absorbed H j := by
  cases t with
  | none =>
    intro u hu k hk
    have h := ht ⟨u,⟨k,hk⟩⟩ hu
    simpa [escapes,hu] using h
  | some i =>
    have h : H.whereAt i.1 = j ∧ H.whereAt i.2.val ≠ j :=
      ⟨ht.1,fun e => ht.2 (e.trans ht.1.symm)⟩
    simp [adviceAt,h] at he

variable {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {C : Mid m K} {R : EntryTable m p K} {u : Probe p K}

theorem neqAt (h : K → ℕ) (x : A K) (i j : ℕ) :
    Meets ((neq i j).run h x) (decide (i ≠ j)) 24 0 := by
  rcases lt_trichotomy i j with h|h|h
  · simp [neq,Code.run,Meets,Run.bind,Run.step,h.le,h.not_ge,h.ne]
  · subst j
    simp [neq,Code.run,Meets,Run.bind,Run.step]
  simp [neq,Code.run,Meets,Run.bind,Run.step,h.not_ge,h.ne']

theorem checkAt (h : K → ℕ) (x : A K) (a : Archive O) (H : Tracks O Y) (i : Items a) :
    Meets ((a.check H i).run h x) (decide (a.escapes H i)) 24 0 := by
  have hh : rootID Y (H.whereAt i.2.val) ≠ rootID Y (H.whereAt i.1) ↔ a.escapes H i :=
    not_congr (id_injective Y).eq_iff
  have hb : decide (rootID Y (H.whereAt i.2.val) ≠ rootID Y (H.whereAt i.1)) =
      decide (a.escapes H i) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hh)
  rw [←hb]
  exact neqAt _ _ _ _

theorem neq_ok (g : Gauge K) (x : A K) (i j : ℕ) :
    Meets ((neq i j).run (height g) x) (decide (i ≠ j)) 24 0 :=
  neqAt (height g) x i j

theorem check_ok (g : Gauge K) (x : A K) (a : Archive O) (H : Tracks O Y) (i : Items a) :
    Meets ((a.check H i).run (height g) x) (decide (a.escapes H i)) 24 0 :=
  checkAt (height g) x a H i

theorem outgoing_ok (g : Gauge K) (x : A K) (H : Tracks O Y)
    (ha : a.Full C R u) (ho : O.Original C R u) :
    Selects g (a.outgoing H) x (fun v => ∀ j, v j = none → a.Absorbed H j)
      (47*m*levels m) 0 := by
  have hi : Fintype.card (Items a) ≤ m := by
    simpa only [Items,Fintype.card_sigma,Fintype.card_coe] using
      Atlas.lists_bound ho.good.valid ha.partners
  have hj : Fintype.card Y.nodes ≤ m := Y.cover.bound.trans (Charge.count_le _)
  have h := GroupWrite.selectedAlong (serial a.itemKey) (serial_length _) (belongs _) (g:=g) (x:=x) (owner:=a.tail H) (ok:=a.escapes H)
    (r:=fun i => .addr (a.tail H i)) (q:=a.check H)
    hi hj (fun _ => ⟨rfl,(by decide : 1 ≤ 12),le_rfl⟩) (check_ok g x a H)
  exact h.map fun _ ht j => exhausted (ht j)

end Archive
end Rank2.Forest
