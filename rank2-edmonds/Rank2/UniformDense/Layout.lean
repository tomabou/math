import Rank2.UniformDense.Batch
import Rank2.Dense.Prepare

/-! The physical output has exactly the three tables used by Data.
Retain the unrestricted matrix and build both arrays of handles. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}
variable {h h' : K → ℕ}

structure Output (K : Type) (n p m : ℕ) where
  base : Grid K n p
  left : Vector (Grid K n 2) m
  right : Vector (Grid K 2 p) m

def decode (x : Output K n p m) : Data n p m K :=
  (block x.base,fun k => block (x.left.get k),fun k => block (x.right.get k))

def pairs (x : Output K n p m) : Bundle n p m K :=
  fun i => (block (x.left.get i),block (x.right.get i))

def Certified (g : Gauge K) (b : ℕ) (a : Input K n p m) (x : Output K n p m) :=
  x.base=a.get 0 ∧ Proper g (ceiling b) (buffers a) (pairs x)

variable {a : Input K n p m} {x : Output K n p m} {z : Results K n p m}

theorem Certified.view (hx : Certified g b a x) :
    decode x=Audit.Dense.pack (buffers a) (pairs x) := by
  unfold decode
  rw [hx.1]
  rfl

theorem Certified.represents (hx : Certified g b a x) :
    Represents (buffers a) (decode x) :=
  hx.view.symm ▸ hx.2.represents

theorem Certified.short (hx : Certified g b a x) (ha : Low g b (buffers a)) :
    Pencil.InputBound g (ceiling b) (decode x) :=
  hx.view.symm ▸ hx.2.short ha

/-- Four per side for addressing, loading a pair, projecting and
returning the handle. The final eight pay for the constant at index 0
and the construction of the record with its three handles. -/
def arrange (a : Input K n p m) (z : Results K n p m) : Run (Output K n p m) :=
  pass (fill fun k => .step (z.get k).1 4) fun l =>
  pass (fill fun k => .step (z.get k).2 4) fun r =>
    .step ⟨a.get 0,l,r⟩ 8

def arrangeW (m : ℕ) := fillW m 4 + 4 + (fillW m 4 + 4 + 8)

theorem arrange_ok (hz : Proper g (ceiling b) (buffers a) (bundle z)) :
    Post (arrange a z) (arrangeW m) 0 (Certified g b a) := by
  have hl (i : Fin m) : Post (.step (z.get i).1 4) 4 0 (fun y => y=(z.get i).1) :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hr (i : Fin m) : Post (.step (z.get i).2 4) 4 0 (fun y => y=(z.get i).2) :=
    ⟨rfl,le_rfl,le_rfl⟩
  unfold arrange arrangeW
  apply (fill_ok hl).pass
  intro l h₁
  apply (fill_ok hr).pass
  intro r h₂
  refine ⟨⟨rfl,?_⟩,le_rfl,le_rfl⟩
  have he : pairs (Output.mk (a.get 0) l r)=bundle z := by
    funext i
    change (block (l.get i),block (r.get i)) = panels (z.get i)
    rw [h₁,h₂]
    rfl
  exact he.symm ▸ hz

end Rank2.UniformDense
