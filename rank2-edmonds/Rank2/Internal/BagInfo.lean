import Rank2.Internal.Roster

/-! Quadratic scans supply the live mask and a single anchor per
class, shared between all boundary tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Frag
open Rank2.Prime (Edge)
open Bag (Live)

abbrev Network (m : ℕ) := Both (Edges m) (Track m)
abbrev Info (m : ℕ) := Both (Mask m) (Track m)

variable {K : Type} [Field K] [DecidableEq K] {m n : ℕ}
    {g : Gauge K} {f p : Fin m → Fin m} {E : Fin m → Fin m → Prop}
    {W : Cells m K} {σ : Fin n → Fin m}

def active (E : Fin m → Fin m → Prop) (f : Fin m → Fin m) :=
  included {x | Live E f x}

def different {A : Wire} (p : Code A (Track m)) (u t : Fin m) : Code A Flag :=
  opposite (.seq (.pair (p.atIdx u) (p.atIdx t)) (Bridge.Scene.same m))

theorem different_ok {A : Wire} {x : A K} {q : Code A (Track m)}
    (h : Cost g q x f 0 0) (u t : Fin m) :
    Tests g (different q u t) x (f u ≠ f t) 18 12 :=
  (Tests.equal (h.get u) (h.get t)).opposite

def live (i : Fin m) : Code (Network m) Flag :=
  opposite (every fun j => opposite (both (different .snd j i)
    (.atIdx (.atIdx .fst i) j)))

def activity (m : ℕ) : Code (Network m) (Mask m) := .tab live
def activityW (m : ℕ) := m*(m*28+3+2)

theorem live_ok (g : Gauge K) (E : Fin m → Fin m → Prop) (f : Fin m → Fin m) (i : Fin m) :
    Tests g (live i) (Bag.matrix E,f) (Live E f i) (m*28+3) 12 := by
  have hp := Cost.fst (D := Track m) (g := g)
    (B := Edges m) (h := 0) (y := Bag.matrix E) (fun _ _ => trivial) f
  have hf := Cost.snd (A := Edges m) (Bag.matrix E) (low_track g f)
  have hh := (Tests.every fun j => ((different_ok hf j i).both
    (at_mask (S := {j | E i j}) (hp.get i) j)).opposite).opposite
  rw [Fintype.card_fin] at hh
  apply hh.iff
  simp only [not_forall,not_not,Live,Set.mem_ofPred_eq]

theorem activity_ok (g : Gauge K) (E : Fin m → Fin m → Prop) (f : Fin m → Fin m) :
    Cost g (activity m) (Bag.matrix E,f) (active E f) (activityW m) 12 :=
  tab_mask (S := {i | Live E f i}) (live_ok g E f)

def anchor (i j : Fin m) : Code (Network m) Flag :=
  both (.seq (.pair (.atIdx .snd j) (.addr j)) (Bridge.Scene.same m))
    (.read (.atIdx .fst j) (.atIdx .snd i))

def findAnchor (i : Fin m) : Code (Network m) (AddrV m) :=
  seek (anchor i) .addr (.addr i)

def anchors (m : ℕ) : Code (Network m) (Track m) := .tab findAnchor

theorem findAnchor_ok (g : Gauge K) (hp : Frame W f σ) (i : Fin m) :
    Yields g (findAnchor i) (Bag.matrix (Edge W),f) (fun j => f j = j ∧ Edge W j (f i))
      (m*23+1) 12 := by
  have hm := Cost.fst (D := Track m) (g := g) (B := Edges m) (h := 0)
    (y := Bag.matrix (Edge W)) (fun _ _ => trivial) f
  have hf := Cost.snd (A := Edges m) (Bag.matrix (Edge W)) (low_track g f)
  have ht (j : Fin m) : Tests g (anchor i j) (Bag.matrix (Edge W),f)
      (f j = j ∧ Edge W j (f i)) 22 12 :=
    (Tests.equal (hf.get j) (Cost.addr g _ j)).both
      (read_mask (S := {x | Edge W j x}) (hm.get j) (hf.get i))
  have he := Yields.seek (A := Network m) (D := AddrV m) (q := .addr)
    (r := .addr i) (R := fun j => f j = j ∧ Edge W j (f i)) (w' := 1) ht
    (fun j e => ⟨j,(Cost.addr ..).weaken le_rfl (by decide),e⟩)
    (fun e => by obtain ⟨j,hj⟩ := hp.pivot i; exact (e j hj).elim)
  rw [Fintype.card_fin] at he
  exact he

def prepare (m : ℕ) : Code (Network m) (Info m) := .pair (activity m) (anchors m)
def infoW (m : ℕ) := activityW m + m*(m*23+1+2)

theorem prepare_ok (g : Gauge K) (hp : Frame W f σ) :
    ∃ p, Pivots W f p ∧ Cost g (prepare m) (Bag.matrix (Edge W),f)
      (active (Edge W) f,p) (infoW m) 12 := by
  have he := findAnchor_ok g hp
  unfold Yields at he
  choose p hq he using he
  exact ⟨p,he,(activity_ok g _ _).pair (tab_track hq)⟩

end Rank2.Internal.Sack
