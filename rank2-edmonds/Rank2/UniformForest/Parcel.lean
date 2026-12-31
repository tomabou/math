import Rank2.UniformForest.Spots

/-! A materialized activation panel, including the flags needed
to skip a refresh or to reject a non-monotone transition. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

namespace Activation
variable {E : Support m} {s : Pointers E p} {e : Fin n → Fin p}
    {D : Sheet m}

structure Parcel (m p : ℕ) where
  cells : Spots m p
  live : Bits m
  same : Bool
  inside : Bool

structure Valid (Y : Memory m p) (L : Expansion m p) (x : Parcel m p) : Prop where
  cells : x.cells.Model L.pins
  live : ∀ i, x.live.get i = L.region i
  same : x.same=true ↔ Y.forest.active = L.region
  inside : x.inside=true ↔ Inside Y.forest.active L.region

variable {a : Spots m p} {f : Window m n}

def build (D : Sheet m) (a : Spots m p) (e : Fin n → Fin p) (f : Window m n) :
    Run (Parcel m p) :=
  let r := fill (a.post e f)
  let l := fill fun i : Fin m => Run.step (r.val.get i).isSome 4
  let b := every fun i => .step (decide ((D.read i).owner.isSome = l.val.get i)) 10
  let u := every fun i => .step (! (D.read i).owner.isSome || l.val.get i) 10
  ⟨⟨⟨some r.val⟩,l.val,b.val,u.val⟩,r.work+l.work+b.work+u.work+24,
    max (max r.peak l.peak) (max b.peak u.peak)⟩

theorem valid (ha : a.Model s) (hd : Describes D Y) (e : Fin n → Fin p)
    (f : Window m n) : Post (build D a e f) (96*m+72) 0
      (Valid Y (Expansion.extend s e f.get)) := by
  let L := Expansion.extend s e f.get
  let r := fill (a.post e f)
  let l := fill fun i : Fin m => Run.step (r.val.get i).isSome 4
  have hr := fill_ok (fun i => Spots.post_ok ha e f i)
  have hl : Post l (fillW m 4) 0 (fun x => ∀ i, x.get i = L.region i) := by
    apply fill_ok (P:=fun i b => b = L.region i)
    intro i
    refine ⟨?_,le_rfl,le_rfl⟩
    change (r.val.get i).isSome = L.region i
    have h : r.val.get i =
        if h : L.region i = true then some (L.pins.spot i h) else none := hr.val i
    rw [h]
    by_cases he : L.region i = true <;> simp [he]
  have hb := every_ok (w:=10) (P:=fun i => Y.forest.active i = L.region i)
    (f:=fun i => .step (decide ((D.read i).owner.isSome = l.val.get i)) 10)
    fun i => ⟨by simp [hd.live,hl.val,Run.step],le_rfl,le_rfl⟩
  have hu := every_ok (w:=10) (P:=fun i => Y.forest.active i=true → L.region i=true)
    (f:=fun i => .step (! (D.read i).owner.isSome || l.val.get i) 10)
    fun i => ⟨by cases he : Y.forest.active i <;>
      simp [hd.live,he,hl.val,Run.step],le_rfl,le_rfl⟩
  exact ⟨⟨hr.val,hl.val,hb.val.trans funext_iff.symm,hu.val⟩,
    (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hr.work hl.work) hb.work) hu.work) 24).trans
      (by unfold fillW sweepW; omega),
    max_le (max_le hr.peak hl.peak) (max_le hb.peak hu.peak)⟩

end Activation
end Rank2.UniformForest
