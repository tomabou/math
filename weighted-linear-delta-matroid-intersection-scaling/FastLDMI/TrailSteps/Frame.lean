import FastLDMI.TrailSteps.Primitive
import FastLDMI.TrailSteps.Guard

/-! The fork reserves one continuation record. The unary step reuses its caller's frame. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}

structure Frame (I K : Type) where
  op : Style K
  order : Bool
  key : I
  first : Cull.Trail I K
  other : Cull.Trail I K
  plane : Plane K

structure Args (I K : Type) where
  mask : Finset I
  task : Cull.Trail I K
  plane : Plane K
  stack : List Bool

def openFrame (w : Style K) (e : Bool) (i : I) (s t : Cull.Trail I K) (p : Plane K) :
    Evaluation (Frame I K) := do
  dispatch
  let a ← load w
  let b ← load e
  let c ← load i
  let l ← load s
  let r ← load t
  let u ← load p
  ⟨⟨a,b,c,l,r,u⟩,[.allocate]⟩

def send (U : Finset I) (t : Cull.Trail I K) (p : Plane K) (s : List Bool) :
    Evaluation (Args I K) := do
  let a ← load U
  let b ← load t
  let c ← load p
  let d ← load s
  let x ← save a
  let y ← save b
  let w ← save c
  let h ← save d
  jump
  pure ⟨x,y,w,h⟩

def receive (j : Trail.Flags K) : Evaluation (Trail.Flags K) := do
  let b ← load j.bits
  let u ← load j.left
  let v ← load j.right
  let d ← load j.free
  pure ⟨b,u,v,d⟩

def tap [LinearOrder I] (U : Finset I) (i : I) (t : Cull.Trail I K) (p : Plane K)
    (b : List Bool) : Evaluation (Args I K) := do
  dispatch
  let j ← load i
  let y ← member U j
  let s ← load b
  let c ← push y s
  let a ← load t
  let d ← load p
  let m ← load U
  let h ← save c
  jump
  pure ⟨m,a,d,h⟩

theorem frame_exact (w : Style K) (e : Bool) (i : I) (s t : Cull.Trail I K) (p : Plane K) :
    (openFrame w e i s t p).Emits ⟨w,e,i,s,t,p⟩ 9 := ⟨rfl,rfl⟩

theorem send_exact (U : Finset I) (t : Cull.Trail I K) (p : Plane K) (s : List Bool) :
    (send U t p s).Emits ⟨U,t,p,s⟩ 9 := ⟨rfl,rfl⟩

theorem receive_exact (j : Trail.Flags K) : (receive j).Emits j 4 := ⟨rfl,rfl⟩

theorem tap_exact [LinearOrder I] (U : Finset I) (i : I) (t : Cull.Trail I K)
    (p : Plane K) (b : List Bool) :
    (tap U i t p b).Emits ⟨U,t,p,decide (i ∈ U)::b⟩ 12 := ⟨rfl,rfl⟩

end
end FastLDMI.TrailSteps

/-! The left subtree gets the input stack. The right subtree gets the exact stack and live bit returned on the left. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}
variable [Field K] {z : K → Bool}

variable [LinearOrder I]

def prepare (z : K → Bool) (U : Finset I) (w : Style K) (e : Bool)
    (i : I) (s t : Cull.Trail I K) (p : Plane K) (b : List Bool) :
    Evaluation (Frame I K × Plane K × Args I K) := do
  let a ← openFrame w e i s t p
  let q ← changePlane a.op a.plane
  let v ← initial z a.order U a.key q
  let u ← send U a.first v b
  pure (a,q,u)

def resume (h : ZeroOracle z) (U : Finset I) (a : Frame I K) (q : Plane K)
    (j : Trail.Flags K) : Evaluation (Trail.Flags K × Args I K) := do
  let f ← receive j
  let r ← turn a.order f
  let v ← second h q r f
  let u ← send U a.other v f.bits
  pure (f,u)

variable [DecidableEq K]

theorem prepare_exact (h : ZeroOracle z) (U : Finset I) (w : Style K) (e : Bool)
    (i : I) (s t : Cull.Trail I K) (p : Plane K) (b : List Bool) :
    (prepare z U w e i s t p b).Emits
      (⟨w,e,i,s,t,p⟩,w.act p,⟨U,s,Trail.beginAt w e U i p,b⟩) 50 := by
  simp only [Evaluation.Emits,prepare,bind_value,bind_events,pure_value,pure_events,
    List.length_append,(frame_exact ..).1,(frame_exact ..).2,
    (change_exact ..).1,(change_exact ..).2,(initial_exact h ..).1,(initial_exact h ..).2,
    (send_exact ..).1,(send_exact ..).2]
  exact ⟨rfl,rfl⟩

omit [LinearOrder I] in
theorem resume_exact (h : ZeroOracle z) (U : Finset I) (a : Frame I K)
    (j : Trail.Flags K) :
    (resume h U a (a.op.act a.plane) j).Emits
      (j,⟨U,a.other,Trail.nextAt a.op a.order a.plane j,j.bits⟩) 45 := by
  simp only [Evaluation.Emits,resume,bind_value,bind_events,pure_value,pure_events,
    List.length_append,(receive_exact ..).1,(receive_exact ..).2,
    (turn_exact ..).1,(turn_exact ..).2,(second_exact h ..).1,(second_exact h ..).2,
    (send_exact ..).1,(send_exact ..).2]
  exact ⟨rfl,rfl⟩

end
end FastLDMI.TrailSteps

/-! Read the right result. Combine the two scalar outputs and return the same list handle. -/

namespace FastLDMI.TrailSteps
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull Steps
noncomputable section

variable {I K : Type}
variable [Field K] {z : K → Bool}

def finish (a : Frame I K) (j k : Trail.Flags K) : Evaluation (Trail.Flags K) := do
  let y ← receive k
  let w ← load a.op
  let temp ← styleBit w
  let c ← coefficient w
  let f ← turn a.order j
  let t ← load y.right
  let r ← times f t
  let s ← load y.left
  let m ← times c s
  let n ← plus r m
  let u ← choose temp n s
  let v ← choose temp s r
  let l ← load y.bits
  let b ← load y.free
  emitFlags l u v b

def joined (w : Style K) (e : Bool) (j k : Trail.Flags K) : Trail.Flags K :=
  let v := Cull.flip e j.right j.left * k.right
  ⟨k.bits,w.left k.left v,w.right k.left v,k.free⟩

theorem finish_exact (a : Frame I K) (j k : Trail.Flags K) :
    (finish a j k).Emits (joined a.op a.order j k) 25 := by
  obtain ⟨w,e,i,s,t,p⟩ := a
  cases w <;> exact ⟨rfl,rfl⟩

end
end FastLDMI.TrailSteps
