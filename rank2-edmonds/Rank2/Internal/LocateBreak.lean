import Rank2.Internal.FlagTests

/-! An explicit search for a boundary obstruction. The first pass
uses live rows, and the second pass is entered only when that first
set of failing columns is empty. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Frag
open Rank2.Prime (Edge)

abbrev Columns (m : ℕ) := Both (Flags m) (Mask m)
abbrev Move (m : ℕ) := Code (Flags m) (Quad m)

variable {K : Type} [Field K] [DecidableEq K] {m n w : ℕ}
    {W : Cells m K} {f p : Fin m → Fin m} {σ : Fin n → Fin m}
    {o u t k l : Fin m} {d : Bool} {q : Move m}

def Found (W : Cells m K) (f p : Fin m → Fin m) (v : Quad m K) :=
  Break W f p v.1.1 v.1.2 v.2.1 v.2.2

def point {A : Wire} (u t k l : Fin m) : Code A (Quad m) :=
  .pair (.pair (.addr u) (.addr t)) (.pair (.addr k) (.addr l))

def lookupRow (d : Bool) (x : Fin m × Fin m) : Move m :=
  seek (FlagTests.row d x.1) (fun y => point y.1 x.1 y.2 x.2)
    (point x.1 x.1 x.1 x.2)

def rowW (m : ℕ) := m*m*67+4

def blocks (m : ℕ) (d : Bool) : Code (Flags m) (Mask m) :=
  .tab (FlagTests.blocked d)

def crossing (x : Fin m × Fin m) : Code (Columns m) Flag :=
  both (.atIdx .snd x.1) (both (.seq .fst (FlagTests.adj x.1 x.2))
    (opposite (.atIdx .snd x.2)))

def pass (d : Bool) (q : Move m) : Move m :=
  .keep (blocks m d)
    (seek crossing (fun x => .seq .fst (lookupRow d x)) (.seq .fst q))

def passW (m w : ℕ) := m*(m*34+9+2)+(m*m*15+(rowW m+w))

def locate (o : Fin m) : Move m :=
  pass true (pass false (point o o o o))
def locateW (m : ℕ) := passW m (passW m 0)

variable (g : Gauge K) (hf : Frame W f σ) (hp : Pivots W f p)
    (hw : Alternates W) (hs : Pairs W f p)

theorem point_ok {A : Wire} (x : A K) (u t k l : Fin m) :
    Cost g (point u t k l) x ((u,t),k,l) 4 0 :=
  ((Cost.addr g x u).pair (Cost.addr g x t)).pair
    ((Cost.addr g x k).pair (Cost.addr g x l))

include hf hp hw hs in
theorem lookupRow_ok (ha : Stage W f p d) (hc : Column W f p d t l) :
    Yields g (lookupRow d (t,l)) (flags W f p) (Found W f p) (rowW m) 12 := by
  unfold lookupRow rowW
  rw [show m*m = Fintype.card (Fin m × Fin m) by simp]
  refine Yields.seek (FlagTests.row_ok g W f p d t) ?_ ?_
  · rintro ⟨u,k⟩ hr
    exact ⟨_,(point_ok g (flags W f p) u t k l).weaken le_rfl (by decide),
      hc.extract hf.part hp hw hs ha hr⟩
  intro hn
  obtain ⟨u,k,he⟩ := hf.row hp hw ha hc.1
  exact (hn (u,k) he).elim

def blocked (W : Cells m K) (f p : Fin m → Fin m) (d : Bool) :=
  included {t | Blocked W f p d t}

theorem crossing_ok (W : Cells m K) (f p : Fin m → Fin m) (d : Bool) (x : Fin m × Fin m) :
    Tests g (crossing x) (flags W f p,blocked W f p d) (Column W f p d x.1 x.2) 14 12 := by
  have hl := Peek.fst (A := Flags m) (B := Mask m) g (flags W f p) (blocked W f p d)
  have hr := Cost.snd (A := Flags m) (flags W f p) (low_mask g {t | Blocked W f p d t})
  obtain ⟨v,hc,e⟩ := FlagTests.adj_ok g W f p x.1 x.2
  have h := Tests.make (hc.pull hl) e
  exact (at_mask hr x.1).both (h.both (at_mask hr x.2).opposite)

include hf hp hw hs in
theorem pass_ok (ha : Stage W f p d)
    (hq : (∀ t, ¬Blocked W f p d t) →
      Yields g q (flags W f p) (Found W f p) w 12) :
    Yields g (pass d q) (flags W f p) (Found W f p) (passW m w) 12 := by
  have hb := tab_mask (S := {t | Blocked W f p d t}) (FlagTests.blocked_ok g W f p d)
  have hl := Peek.fst (A := Flags m) (B := Mask m) g (flags W f p) (blocked W f p d)
  unfold pass passW
  rw [show m*m = Fintype.card (Fin m × Fin m) by simp]
  refine Yields.keep hb (Yields.seek (crossing_ok g W f p d) ?_ ?_)
  · rintro ⟨t,l⟩ hc
    obtain ⟨v,hv,e⟩ := lookupRow_ok g hf hp hw hs ha hc
    exact ⟨_,(hv.pull hl).weaken (Nat.le_add_right ..) le_rfl,e⟩
  · intro hn
    have hnone (t) (ht : Blocked W f p d t) : False := by
      obtain ⟨u,l,he⟩ := hf.column ⟨t,ht⟩
      exact hn (u,l) he
    obtain ⟨v,hv,e⟩ := hq hnone
    exact ⟨_,(hv.pull hl).weaken (Nat.le_add_left ..) le_rfl,e⟩

include hf hp hw hs in
theorem locate_ok (o : Fin m) (ha : Atomic (web W hw) Set.univ)
    (hn : ¬Naji.Prime (Edge W)) :
    Yields g (locate o) (flags W f p) (Found W f p) (locateW m) 12 := by
  unfold locate locateW
  refine pass_ok g hf hp hw hs (by simp [Stage]) ?_
  intro h
  have ht := Stage.false_of_absent hs h
  refine pass_ok g hf hp hw hs ht ?_
  intro e
  obtain ⟨t,he⟩ := hf.blocked hp hw ha hn ht
  exact (e t he).elim

end Rank2.Internal.Sack
