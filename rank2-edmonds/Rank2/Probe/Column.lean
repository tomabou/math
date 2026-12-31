import Rank2.Internal.SeatPartner
import Rank2.Probe.Math
import Rank2.Union.Scan
import Rank2.Internal.Val

/-! One scan of actual terminal columns. The same code is used for
two compressed columns and for finding a final original column. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Lens
variable {s : Layout m q} {H : Flat q K} {u₀ v₀ : Line q → K} {g : Gauge K} {h h' : ℕ}
  {z : Fin d → K} {α β : Fin 2}

open Code Internal Large Large.Flow
variable [DecidableEq K] {vT : Line m → Line m → K}
  {E : Finset (Line m)} {A₀ : Wire}

open Internal.Frag
variable [Fintype J]
abbrev End (m q : ℕ) (J : Type) := Both (Flat.Weights q) (Mat (Line m) J)

def unequal (s : Layout m q) (C : Route q) (e : s.Pin × J) :
    Code (End m q J) Flag :=
  opposite (.isZero (.sub (.get .snd e.1.val e.2)
    (.mul (.atIdx .fst (s.index e.1)) (.get .snd (s.peer C e.1) e.2))))

abbrev broken (s : Layout m q) (H : Flat q K) (D : Matrix T J K) (e : s.Pin × J) :=
  D e.1.val e.2 ≠ H.wt (s.index e.1) * D (s.peer H.toRoute e.1) e.2

def endH (h : ℕ) := 64*(h+1)

theorem unequal_ok (s : Layout m q) (hw : ∀ i, height g (H.wt i) ≤ h)
    (hd : Small g h D) (e : s.Pin × J) :
    Tests (unequal s H.toRoute e) (height g) (H.wt,D) (broken s H D e) 64 (endH h) := by
  have hl : Low g h (End m q J) (H.wt,D) := ⟨hw,hd⟩
  have hv := Cost.static (A:=End m q J) (x:=(H.wt,D)) (unequal s H.toRoute e) hl
  have hb : cap (unequal s H.toRoute e) ≤ 64 := by
    simp [Internal.cap,unequal,opposite,Code.get,atIdx,Code.sub,Code.mul]
  refine ⟨_,?_,hv.run.weaken hb (Nat.mul_le_mul_right _ hb)⟩
  rw [unequal,val_opposite]
  simp [broken,sub_eq_zero]

open Layout.Seat

def peerValue (s : Layout m q) (C : Route q) (u : Position s) (j : J) :
    Code (End m q J) Scalar :=
  let p := (Code.get .snd (source s u) j : Code (End m q J) Scalar)
  .cond (.isZero (.atIdx .fst u.val)) p
    (.cond (.le (.number 1) (.number (tag (s.slot (C.root u.val).1))))
      (.get .snd (other s C u) j) p)

theorem peerValue_ok (s : Layout m q) (hv : H.Valid)
    (D : Matrix (Line m) J K) (u : Position s) (j : J) :
    val (peerValue s H.toRoute u j) (H.wt,D) = D (partner s H.toRoute u) j := by
  by_cases he : H.wt u.val = 0
  · have hn : u.val ∉ H.live := mt (hv.nz _).mpr (not_not_intro he)
    simp [peerValue,partner,hn,he]
  have hi := (hv.nz _).mp he
  cases hs : s.slot (H.root u.val).1 <;> simp [peerValue,partner,other,he,hi,hs,tag]

def slotValue (s : Layout m q) (C : Route q) (u : Position s) (j : J) :
    Code (End m q J) Flag :=
  opposite (.isZero (.sub (.get .snd (source s u) j)
    (.mul (.atIdx .fst u.val) (peerValue s C u j))))

def compareSlot (s : Layout m q) (C : Route q) (e : Line q × J) :
    Code (End m q J) Flag :=
  .cond (.le (.number 1) (.number (tag (s.slot e.1.1))))
    (if h : (s.slot e.1.1).isSome then slotValue s C ⟨e.1,h⟩ e.2 else .flag false)
    (.flag false)

def fault (s : Layout m q) (H : Flat q K) (D : Matrix T J K) (e : Line q × J) :=
  ∃ h : (s.slot e.1.1).isSome = true, broken s H D (pin s ⟨e.1,h⟩,e.2)

theorem compareSlot_ok (s : Layout m q) (hv' : H.Valid) (hw : ∀ i, height g (H.wt i) ≤ h)
    (hd : Small g h D) (e : Line q × J) :
    Tests (compareSlot s H.toRoute e) (height g) (H.wt,D) (fault s H D e) 64 (endH h) := by
  have hl : Low g h (End m q J) (H.wt,D) := ⟨hw,hd⟩
  have hv := Cost.static (A:=End m q J) (x:=(H.wt,D)) (compareSlot s H.toRoute e) hl
  have hb : cap (compareSlot s H.toRoute e) ≤ 64 := by
    unfold compareSlot
    split <;> simp [Internal.cap,slotValue,peerValue,opposite,Code.get,atIdx,Code.sub,Code.mul]
  refine ⟨_,?_,hv.run.weaken hb (Nat.mul_le_mul_right _ hb)⟩
  have ht : 1 ≤ tag (s.slot e.1.1) ↔ (s.slot e.1.1).isSome = true := by
    cases s.slot e.1.1 <;> simp [tag]
  unfold compareSlot fault
  by_cases he : (s.slot e.1.1).isSome = true
  · rw [dite_eq_left he]
    simp [ht,he,slotValue,broken,pin_index]
    rw [val_opposite]
    simp [sub_eq_zero,peerValue_ok s hv',partner_eq]
    rfl
  rw [dite_eq_right he]
  simp [he,ht]

def terminal (s : Layout m q) (C : Route q) (J : Type) [Fintype J] [Online.Address J] :
    Flow (End m q J) (End m q J) (Option J) :=
  (Flow.seek (compareSlot s C) (Online.ordered (Finset.univ : Finset (Line q × J)))).bind
    fun o => ret (o.map Prod.snd)

def Verdict (B : Mid m K) (D : Matrix T J K) (a : T → K) (S : Area m) : Option J → Prop
  | none => Clip B D S a
  | some j => ¬ Clip B (replicateCol Unit (D.col j)) S a

theorem terminal_ok [Online.Address J] (hs : Correct s B a H) (hw : ∀ i, height g (H.wt i) ≤ h)
    (hd : Small g h D) :
    ∃ o, Verdict B D a s.area o ∧ Holds (terminal s H.toRoute J) (height g)
      (H.wt,D) (H.wt,D) o (2*q*Fintype.card J*65) (endH h) := by
  classical
  let L := (Online.ordered (Finset.univ : Finset (Line q × J)))
  let o := L.find? fun e => decide (fault s H D e)
  have hr := Keys.first_ok (p:=fault s H D) (compareSlot_ok s hs.valid hw hd) L
  refine ⟨o.map Prod.snd,?_,(hr.bind (f:=fun r : Option (Line q × J) => ret (r.map Prod.snd))
    (ret_spec (A:=End m q J) (o.map Prod.snd) (height g) (H.wt,D))).weaken ?_ (max_le le_rfl (Nat.zero_le _))⟩
  · cases ho : o with
    | none =>
      apply (hs.total D).mpr
      intro j
      apply (hs.rules _).mp
      intro i
      obtain ⟨u,rfl⟩ := onto s i
      have he := List.find?_eq_none.mp ho (u.val,j) (by simp [L])
      exact not_not.mp (fun h => he (decide_eq_true ⟨u.property,h⟩))
    | some e =>
      have hdec : decide (fault s H D e) = true := List.find?_some (p:=fun e => decide (fault s H D e)) ho
      obtain ⟨he,hh⟩ := of_decide_eq_true hdec
      intro hc
      exact hh ((hs.rules _).mpr ((hs.test _).mpr hc) (pin s ⟨e.1,he⟩))
  · simp [L,Line,mul_comm,mul_left_comm,mul_assoc]

end Lens
end Rank2.Local
