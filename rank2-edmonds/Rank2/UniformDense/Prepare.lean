import Rank2.UniformDense.Copy
import Rank2.UniformDense.Layout

/-! A single executable procedure for all sizes. It does not construct
a shape-specific instruction tree. Nine startup steps cover loading
the dimensions and input handle, setting the procedure and monitor
handles, constructing the argument frame and transferring control. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}
variable {h h' : K → ℕ}
variable {a : Buffers n p m K} {v : Input K n p m} {y : Output K n p m}

structure Spec (g : Gauge K) (b : ℕ) (a : Buffers n p m K) (y : Output K n p m) : Prop where
  product : Proper g (ceiling b) a (pairs y)
  represents : Represents a (decode y)
  short : Pencil.InputBound g (ceiling b) (decode y)

theorem Certified.spec (hx : Certified g b v y) (ha : Low g b (buffers v)) :
    Spec g b (buffers v) y := ⟨hx.2,hx.represents,hx.short ha⟩

/-- All three resulting matrices admit a common scale individually.
The witnesses are mathematical certificates and are not computed. -/
theorem Spec.common (hy : Spec g b a y) :
    (∃ d, Panel g d (ceiling b*(n*p)) (Pencil.base (decode y))) ∧
    (∃ d, Panel g d (ceiling b*(n*(m*2))) (Pencil.u (decode y))) ∧
    (∃ d, Panel g d (ceiling b*((m*2)*p)) (Pencil.v (decode y))) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Fintype.card_fin] using Panel.common hy.short.1
  · simpa only [Fintype.card_fin,line_size] using Panel.common hy.short.2.1
  simpa only [Fintype.card_fin,line_size] using Panel.common hy.short.2.2

variable [DecidableEq K]

def native (h : K → ℕ) (v : Input K n p m) : Run (Output K n p m) :=
  tick 9 <| pass (process h v) (arrange v)

def uniform (h : K → ℕ) (a : Buffers n p m K) : Run (Output K n p m) :=
  tick 9 <| pass (materialize h a) (native h)

def nativeW (n p m : ℕ) := 700*(m*n*p)+220*extent n p m

def budget (n p m : ℕ) := 800*((m+1)*n*p)+400*extent n p m

theorem native_ok (ha : Low g b (buffers v)) (hp : Promise 2 (buffers v)) :
    Post (native (height g) v) (nativeW n p m) (ceiling b) (Spec g b (buffers v)) := by
  have h₀ := (process_ok ha hp).pass (f:=arrange v)
    (fun _ hz => (arrange_ok hz).imp fun _ hy => hy.spec ha)
  exact (h₀.tick 9).mono (by unfold nativeW processW extent arrangeW fillW;omega) (by omega)

theorem uniform_ok (ha : Low g b a) (hp : Promise 2 a) :
    Post (uniform (height g) a) (budget n p m) (ceiling b) (Spec g b a) := by
  have hh (v : Input K n p m) (hv : buffers v=a) :
      Post (native (height g) v) (nativeW n p m) (ceiling b) (Spec g b a) := by
    subst a
    exact native_ok ha hp
  exact (((materialize_ok ha).pass hh).tick 9).mono (by
    unfold budget nativeW copyW extent
    ring_nf
    omega) (by unfold ceiling;omega)

theorem native_same (v : Input K n p m) : Same (native h v) (native h' v) :=
  ((process_same v).pass (fun _ => Same.refl _)).tick 9

theorem uniform_same (a : Buffers n p m K) : Same (uniform h a) (uniform h' a) :=
  ((materialize_same a).pass (fun v => native_same v)).tick 9

theorem native_correct (hp : Promise 2 (buffers v)) :
    Represents (buffers v) (decode (native (fun _ => 0) v).val) ∧
      (native (fun _ => 0) v).work ≤ nativeW n p m := by
  have h₀ := native_ok (g:=none) (b:=0) (fun _ _ _ => le_rfl) hp
  exact ⟨h₀.val.represents,h₀.work⟩

theorem uniform_correct (hp : Promise 2 a) :
    Represents a (decode (uniform (fun _ => 0) a).val) ∧
      (uniform (fun _ => 0) a).work ≤ budget n p m := by
  have h₀ := uniform_ok (g:=none) (b:=0) (fun _ _ _ => le_rfl) hp
  exact ⟨h₀.val.represents,h₀.work⟩

end Rank2.UniformDense
