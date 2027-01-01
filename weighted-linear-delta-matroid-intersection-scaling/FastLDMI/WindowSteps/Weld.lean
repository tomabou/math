import FastLDMI.WindowSteps.Node

/-! Three overlays, then the matrix repair. Both bed handles are fetched once. The positivity proof for a nonempty box is erased. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq V] [Field K]

variable {k : ℕ}

def overlay (v : Axis V) (C : Finset V) (x y : V → U) : Trace (V → U) := do
  let i ← read (axis v)
  let s ← move C
  let a ← read x
  let b ← read y
  call (.overlay i.get s a b)

omit [Field K] in
theorem overlay_eq (v : Axis V) (C : Finset V) (x y : V → U) :
    (overlay v C x y).value = (Tiles.overlay v C x y).value ∧
      (overlay v C x y).cost = (Tiles.overlay v C x y).cost + 8 := by
  refine ⟨rfl,?_⟩
  simp only [overlay,bind_cost,read_cost,read_value,move_cost,move_value,Handle.get,
    call_cost,Call.run]
  omega

def repair (v : Axis V) (b : Axis (Fin k)) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (x y : Matrix V V K)
    (c : Session.Capsule (Fin k) K) : Trace (Matrix V V K) := do
  let i ← move (axis v)
  let j ← move (axis b)
  let f ← move e
  let r ← move g
  let s ← move C
  let u ← read x
  let w ← read y
  let d ← move c
  call (.matrix i.get j.get h f r s u w d)

theorem repair_eq (v : Axis V) (b : Axis (Fin k)) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (x y : Matrix V V K)
    (c : Session.Capsule (Fin k) K) :
    let p := repair v b h e g C x y c
    let q := Tiles.matrix v b h e g C x y c
    p.value = q.value ∧ p.cost = q.cost + 17 := by
  refine ⟨rfl,?_⟩
  simp only [repair,bind_cost,read_cost,read_value,move_cost,move_value,Handle.get,
    call_cost,Call.run]
  omega

def emitStore (b : Bed V K) (a : V → Twig V K) : Trace (Store V K) := do
  allocate
  let p ← put b
  let q ← put a
  pure ⟨p,q⟩

def weld (v : Axis V) (b : Axis (Fin k)) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (x y : Store V K)
    (c : Session.Capsule (Fin k) K) : Trace (Store V K) := do
  let a ← read x.toBed
  let d ← read y.toBed
  let m ← overlay v C a.m d.m
  let q ← overlay v C a.q d.q
  let t ← overlay v C x.nodes y.nodes
  let B ← repair v b h e g C a.B d.B c
  let w ← emitBed m q B
  emitStore w t

theorem weld_eq (v : Axis V) (b : Axis (Fin k)) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (x y : Store V K)
    (c : Session.Capsule (Fin k) K) :
    measured (weld v b h e g C x y c) = Tiles.weld v b h e g C x y c := by
  apply measured_eq rfl
  simp only [weld,Tiles.weld,bind_cost,read_cost,read_value,
    (overlay_eq ..).2,(repair_eq ..).2,emitBed,emitStore,put_cost,allocate_cost,pure_cost]
  change _ = _ + 50
  omega

end
end FastLDMI.WindowSteps

/-! At installation the view consists of two index arrays and a source reference. Its interpretation describes later indexed accesses. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}

structure View (V U K : Type) where
  into : V → U
  out : U → V
  source : Store U K

def View.decode (p : View V U K) : Store V K :=
  Recode.view p.into p.out p.source

def capture (e : V → U) (g : U → V) (x : Store U K) : Trace (View V U K) := do
  allocate
  let f ← move e
  let r ← move g
  let y ← move x
  put ⟨f,r,y⟩

theorem capture_eq (e : V → U) (g : U → V) (x : Store U K) :
    (capture e g x).value.decode = Recode.view e g x ∧ (capture e g x).cost = 8 :=
  ⟨rfl,rfl⟩

/-- A single finite axis stores its tag, the width and a reference to a
fixed four-word shape. No index enumeration is involved. -/
def order (n : ℕ) : Trace (Handle (Boxes.order n)) := do
  allocate
  let _ ← put 0
  let _ ← move n
  let c ← literal (⟨1,0,0,0⟩ : Coefficients)
  let _ ← put c
  put (axis (Boxes.order n))

theorem order_eq (n : ℕ) :
    (order n).value.get = Axis.fin n ⟨1,0,0,0⟩ ∧ (order n).cost = 7 :=
  ⟨rfl,rfl⟩

def sizeCheck (p : Ship.Packet V K) : Trace (Decidable (0 < p.box.n)) :=
  ⟨inferInstance,[.step .load,.step .load,.step .compare,.step .branch]⟩

end
end FastLDMI.WindowSteps
