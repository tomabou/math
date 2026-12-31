import Rank2.Internal.AuditWalk

/-! The machine for a path prefix. A transition only reads a parent,
compares the current vertex to the root, checks the permitted mask,
and either preserves the old state or extends the path by one vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Grow
open Expose.Play Internal Internal.Cut

abbrev Call (m : ℕ) := Both (Track m) (Both (Cut.Mask m) (Pair m))
abbrev MapW (m : ℕ) := Table (Fin (m+1)) (AddrV m)
abbrev Reply (m : ℕ) := Both Index (Both (AddrV m) (MapW m))
abbrev Now (m : ℕ) := Both (Call m) (Reply m)

variable {m w h : ℕ} {X Y A : Set (Fin m)} {p : Parent m} {v t x r : Fin m}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def query (p : Parent m) (Y : Set (Fin m)) (t r : Fin m) : Call m K :=
  (p,included Y,t,r)

def report (n : ℕ) (v : Fin m) (w : Route m) : Reply m K := (n,v,w)

def same {B : Wire} (i j : Code B (AddrV m)) : Code B Flag :=
  Frag.both (.le (.toNat i) (.toNat j)) (.le (.toNat j) (.toNat i))

theorem same_ok {B : Wire} {i j : Code B (AddrV m)} {a : B K}
    (hi : Cost g i a x w 0) (hj : Cost g j a v h 0) :
    Tests g (same i j) a (x = v) (2*(w+h)+8) 0 := by
  have ht := (hi.index.le hj.index).both (hj.index.le hi.index)
  exact (ht.iff (le_antisymm_iff.symm.trans Fin.ext_iff.symm)).weaken (by omega) le_rfl

def origin (m : ℕ) : Code (Call m) (Reply m) :=
  let t : Code (Call m) (AddrV m) := .seq (.seq .snd .snd) .fst
  .pair (.number 0) (.pair t (.tab fun _ => t))

theorem origin_ok (g : Gauge K) (p : Parent m) (Y : Set (Fin m)) (t r : Fin m) :
    Cost g (origin m) (query p Y t r) (report 0 t (fun _ => t)) (2*m+3) 0 := by
  have hs := (Peek.snd (A := Track m) (B := Both (Cut.Mask m) (Pair m))
    g p (included Y,t,r)).right.left.cost (h := 0) trivial
  have ht := Cost.table (I := Fin (m+1)) (B := AddrV m) (v := fun _ => t) (fun _ => hs)
  rw [Fintype.card_fin] at ht
  exact ((Cost.number g (A := Call m) (query p Y t r) 0).pair (hs.pair ht)).weaken
    (by omega) le_rfl

def forward (m : ℕ) : Code (Now m) Flag :=
  let P : Code (Now m) (Track m) := .seq .fst .fst
  let Y : Code (Now m) (Cut.Mask m) := .seq (.seq .fst .snd) .fst
  let v : Code (Now m) (AddrV m) := .seq (.seq .snd .snd) .fst
  let r : Code (Now m) (AddrV m) := .seq (.seq (.seq .fst .snd) .snd) .snd
  Frag.both (Frag.opposite (same v r)) (.read Y (.read P v))

def append (i : Fin m) : Code (Now m) (Reply m) :=
  let P : Code (Now m) (Track m) := .seq .fst .fst
  let v : Code (Now m) (AddrV m) := .seq (.seq .snd .snd) .fst
  let w : Code (Now m) (MapW m) := .seq (.seq .snd .snd) .snd
  .pair (.number (i.val+1)) (.pair (.read P v) (.write w (.addr i.succ) (.read P v)))

def proceed (i : Fin m) : Code (Now m) (Reply m) := .cond (forward m) (append i) .snd

theorem forward_ok (g : Gauge K) (p : Parent m) (Y : Set (Fin m))
    (t r v : Fin m) (n : ℕ) (w : Route m) :
    Tests g (forward m) (query p Y t r,report n v w) (v ≠ r ∧ p v ∈ Y) 14 0 := by
  have hl := Peek.fst (A := Call m) (B := Reply m) g (query p Y t r) (report n v w)
  have hr := Peek.snd (A := Call m) (B := Reply m) g (query p Y t r) (report n v w)
  have hv := hr.right.left.cost (h := 0) trivial
  have hs := hl.right.right.right.cost (h := 0) trivial
  exact (same_ok hv hs).opposite.both
    (read_mask (hl.right.left.cost (low_mask g Y)) ((hl.left.cost (low_track g p)).read hv))

theorem append_ok (g : Gauge K) (p : Parent m) (Y : Set (Fin m))
    (t r v : Fin m) (i : Fin m) (w : Route m) :
    Cost g (append i) (query p Y t r,report i.val v w)
      (report (i.val+1) (p v) (Function.update w i.succ (p v))) 5 0 := by
  let z : Now m K := (query p Y t r,report i.val v w)
  have hl := Peek.fst (A := Call m) (B := Reply m) g (query p Y t r) (report i.val v w)
  have hr := Peek.snd (A := Call m) (B := Reply m) g (query p Y t r) (report i.val v w)
  have hv := (hl.left.cost (low_track g p)).read (hr.right.left.cost (h := 0) trivial)
  have hw := hr.right.right.cost (h := 0) (fun _ => trivial)
  have ht := hw.set (Cost.addr g (A := Now m) z i.succ) hv
  exact (Cost.number g (A := Now m) z (i.val+1)).pair (hv.pair ht)

theorem proceed_move (g : Gauge K) (t : Fin m) (i : Fin m) (w : Route m)
    (hn : v ≠ r) (hy : p v ∈ Y) :
    Cost g (proceed i) (query p Y t r,report i.val v w)
      (report (i.val+1) (p v) (Function.update w i.succ (p v))) 20 0 :=
  (forward_ok ..).pos ⟨hn,hy⟩ (append_ok ..)

theorem proceed_wait (g : Gauge K) (t : Fin m) (i : Fin m) (n : ℕ) (w : Route m)
    (hn : ¬(v ≠ r ∧ p v ∈ Y)) :
    Cost g (proceed i) (query p Y t r,report n v w) (report n v w) 20 0 := by
  have hw := Cost.snd (A := Call m) (B := Reply m) (g := g) (h := 0)
    (y := report n v w) (query p Y t r) ⟨trivial,trivial,fun _ => trivial⟩
  exact (forward_ok ..).neg hn (hw.weaken (W := 5) (by decide) le_rfl)

end Rank2.Audit.Grow
