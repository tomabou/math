import NR53.AlarmShift
import NR53.SegPointCost

/-! A target leaf has precisely one slope and score. A point read descends by position, so targets can have the same score without an assumption of uniqueness. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}

section
variable {A B : Set Atom} {x y : Atom} {u v : Tag}
variable {a b : Pick} {h g : Panel}

abbrev Tree := Seg.File Panel Tag
def maps (d : ℕ) (z : Tree) (f : Mem Atom) := Seg.Packed rules d 0 0 z f
def changeAt (d : ℕ) (z : Tree) (q : ℕ × ℕ) (u : Tag) :=
  Seg.edit rules q u d 0 0 z
def range (q : ℕ × ℕ) (u : Tag) (f : Mem Atom) := Seg.modify rules q u f
def value (h : Panel) : Atom := (choose h.1 (choose h.2.1 h.2.2)).2
def leaf (d : ℕ) (z : Tree) (i : ℕ) := value (Seg.atLeaf rules d 0 0 (2^d) i z)

variable {z : Tree} {f : Mem Atom} {q : ℕ × ℕ}

theorem maps.empty : maps d (Seg.blank rules) (fun _ => seed) := Seg.initial

theorem maps.write (e : maps d z f) : maps d (changeAt d z q u) (range q u f) :=
  Seg.Packed.edit e

theorem range_eq :
    range q u f i = if q.1 ≤ i ∧ i < q.2 then act u (f i) else f i := by
  simp [range,Seg.modify,Seg.inside,rules]

theorem range_point :
    range (i,i+1) u f = store f i (act u (f i)) := by
  funext j
  rw [range_eq,store]
  split_ifs <;> first | rfl | (congr 2 <;> omega)

theorem Ranks.value (e : Ranks {x} h) : Alarm.value h = x := by
  have v (i) (a : i < 3) : (get h i).1 = true → (get h i).2 = x :=
    fun g => (e.valid i a g).1
  have r := (e.covers x rfl).1
  have a : h.1.1 = true → h.1.2 = x := v 0 (by decide)
  have b : h.2.1.1 = true → h.2.1.2 = x := v 1 (by decide)
  have c : h.2.2.1 = true → h.2.2.2 = x := v 2 (by decide)
  unfold get at r
  unfold Alarm.value choose
  split_ifs <;> simp_all
  apply c
  split_ifs at r <;> simp_all

theorem maps.leaf (e : maps d z f) (r : i < 2^d) : Alarm.leaf d z i = f i := by
  have v := Seg.Packed.at_leaf (i:=i) e (by simp [Seg.region,r])
  exact Ranks.value v

theorem maps.panel (e : maps d z f) :
    Ranks (Seg.values 0 d f) (z 0).1 := Seg.Packed.root e

end

/-! One directed bank. Each target has a source tournament. The global range tree records the sum of the target's progress and the tournament's root, even at targets with no current source. -/
section
open Tournament

abbrev Lane := Tree × Grid ℕ
abbrev Targets := Mem (ℕ × ℤ)

def encode (P : Targets) (H : Grid ℕ) (j : ℕ) : Atom :=
  (j,(P j).1,(P j).2 + (H j 1:ℤ))

structure Tracks (n d : ℕ) (P : Targets) (K : Grid ℕ) (z : Lane) : Prop where
  trees : ∀ j < 2^d, Good n (K j) (z.2 j)
  globalTree : maps d z.1 (encode P z.2)

def replaceAt (d : ℕ) (z : Lane) (j : ℕ) (h : Mem ℕ) : Lane :=
  let t := (h 1:ℤ) - z.2 j 1
  (changeAt d z.1 (j,j+1) (shift t),store z.2 j h)

def put (n d : ℕ) (z : Lane) (j i w : ℕ) := replaceAt d z j (edit n (z.2 j) i w)

def setKey (K : Grid ℕ) (j i w : ℕ) := store K j (store (K j) i w)

def inspect (d : ℕ) (z : Lane) (j : ℕ) :=
  let a := leaf d z.1 j
  (a.2.1,a.2.2 - (z.2 j 1:ℤ))

def price (t d : ℕ) (z : Lane) (j : ℕ) := (t:ℤ) - (inspect d z j).2

variable {z : Lane} {P : Targets} {K : Grid ℕ}

theorem shift_act {x : Atom} {t : ℤ} :
    act (shift t) x = (x.1,x.2.1,x.2.2+t) := by simp [act,shift,get]

theorem encode_changed (P : Targets) (H : Grid ℕ) (j : ℕ) (v : Mem ℕ) :
    range (j,j+1) (shift ((v 1:ℤ)-H j 1)) (encode P H) =
      encode P (store H j v) := by
  rw [range_point]
  funext k
  by_cases a : k = j
  · subst k
    simp [shift_act,encode]
  · simp [encode,store_other _ _ a]

theorem Tracks.put (e : Tracks n d P K z) (a : i < n) :
    Tracks n d P (setKey K j i w) (Alarm.put n d z j i w) := by
  constructor
  · intro k l
    change Good n (store K j (store (K j) i w) k)
      (store z.2 j (edit n (z.2 j) i w) k)
    by_cases u : k = j
    · subst k
      rw [store_same,store_same,Tournament.change (e.trees j l) a]
      exact good _ _
    rw [store_other _ _ u,store_other _ _ u];exact e.trees k l
  · have t := e.globalTree.write (q:=(j,j+1))
      (u:=shift (((edit n (z.2 j) i w) 1:ℤ)-z.2 j 1))
    rw [encode_changed] at t
    exact t

theorem Tracks.inspect (e : Tracks n d P K z) (v : j < 2^d) :
    Alarm.inspect d z j = P j := by
  simp [Alarm.inspect,e.globalTree.leaf v,encode]

theorem Tracks.price (e : Tracks n d P K z) (v : j < 2^d) {y : ℤ}
    (g : (P j).2 = progress t y) : Alarm.price t d z j = y := by
  rw [Alarm.price,e.inspect v,g,progress];omega

end

end NR53.Alarm
