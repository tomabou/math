import FastLDMI.Audit.SheetLease.Invocation

/-! # All four shear invocations of the sparse external update -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Unroll Shear Mutation Steps
noncomputable section

set_option maxHeartbeats 46000
variable {V W K : Type} [DecidableEq V] [Field K]

open PrivateBatch Polar Small
variable [DecidableEq K]


def panel (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t : ℕ) (b : Bool) := do
  let A ← paid (External.zeros v w K)
  let p ← take v w C D s r k t b A
  let y ← paid (Pulse.snd p)
  paid (Pulse.snd y)

theorem panel_eq (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t : ℕ) (b : Bool) :
    Verified (panel v w C D s r k t b) (External.panel v w C D s r k t b) := by
  unfold panel External.panel
  apply Verified.seq (unmodified _); intro A
  apply Verified.seq (used _ _ _ _ _ _ _ _ _ _); intro p
  apply Verified.seq (unmodified _); intro y
  exact unmodified _

def core (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t : ℕ) (M : Matrix V V K) := do
  let L ← panel v w C D s s k t true
  let N ← panel v w C D s r k t false
  paid (External.sandwich v C L M N)

theorem core_eq (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t : ℕ) (M : Matrix V V K) :
    Verified (core v w C D s r k t M) (External.core v w C D s r k t M) := by
  unfold core External.core
  apply Verified.seq (panel_eq _ _ _ _ _ _ _ _ _); intro L
  apply Verified.seq (panel_eq _ _ _ _ _ _ _ _ _); intro N
  exact unmodified _

variable [Fintype W] [DecidableEq W]
def action (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t d : ℕ) (b : Bool) (E : Matrix W V K) := do
  let A ← paid (External.turn v w C E)
  let p ← take v w C D s r k t b A
  paid (External.flush G v w C d p)

theorem action_eq (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t d : ℕ) (b : Bool) (E : Matrix W V K) :
    Verified (action G v w C D s r k t d b E)
      (External.action G v w C D s r k t d b E) := by
  unfold action External.action
  apply Verified.seq (unmodified _); intro A
  apply Verified.seq (used _ _ _ _ _ _ _ _ _ _); intro p
  exact unmodified _

def thin (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t d : ℕ) (m : V → V)
    (M : Matrix V V K) (E : Matrix W V K) := do
  let L ← core v w C D s r k t M
  let F ← action G v w C D s s k t d false E
  let H ← paid (External.pair v w C m F L)
  action G v w C D s r k t d true H

theorem thin_eq (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t d : ℕ) (m : V → V)
    (M : Matrix V V K) (E : Matrix W V K) :
    Verified (thin G v w C D s r k t d m M E)
      (External.thin G v w C D s r k t d m M E) := by
  unfold thin External.thin
  apply Verified.seq (core_eq _ _ _ _ _ _ _ _ _); intro L
  apply Verified.seq (action_eq _ _ _ _ _ _ _ _ _ _ _ _); intro F
  apply Verified.seq (unmodified _); intro H
  exact action_eq _ _ _ _ _ _ _ _ _ _ _ _

theorem four (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Unroll.Event V K)) (k t d : ℕ) (m : V → V)
    (M : Matrix V V K) (E : Matrix W V K) :
    let j := (thin G v w C D s r k t d m M E).calls
    j.length = 4 ∧ j.map Job.reverse = [true,false,false,true] := ⟨rfl,rfl⟩

def short (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V) (a k c : ℕ)
    (m : V → V) (x y : Store V K) (M : Matrix V V K) (E : Matrix W V K) := do
  let t ← paid (External.sq k)
  let b ← paid (External.scale c k)
  let u ← paid (External.scale b 3)
  let z ← paid (External.quotient a t)
  let d ← paid (External.root a)
  let s ← paid (External.tape v C a x)
  let r ← paid (External.tape v C a y)
  thin G v w C D s r u z d m M E

theorem short_eq (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V) (a k c : ℕ)
    (m : V → V) (x y : Store V K) (M : Matrix V V K) (E : Matrix W V K) :
    Verified (short G v w C D a k c m x y M E)
      (External.short G v w C D a k c m x y M E) := by
  unfold short External.short
  apply Verified.seq (unmodified _); intro t
  apply Verified.seq (unmodified _); intro b
  apply Verified.seq (unmodified _); intro u
  apply Verified.seq (unmodified _); intro z
  apply Verified.seq (unmodified _); intro d
  apply Verified.seq (unmodified _); intro s
  apply Verified.seq (unmodified _); intro r
  exact thin_eq _ _ _ _ _ _ _ _ _ _ _ _ _

def route (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V) (c : ℕ)
    (m : V → V) (x : Store V K) (z : Answer V K) (E : Matrix W V K) := do
  let a ← paid (External.size v C)
  let k ← paid (External.size v D)
  let t ← paid (External.fourth k)
  let b ← paid (Pulse.le t a)
  SheetLease.choose b (fun _ => short G v w C D a k c m x z.out z.rotation E)
    (fun _ => paid (External.dense G v w C a z.rotation E))

theorem route_eq (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V) (c : ℕ)
    (m : V → V) (x : Store V K) (z : Answer V K) (E : Matrix W V K) :
    Verified (route G v w C D c m x z E) (External.route G v w C D c m x z E) := by
  unfold route External.route
  apply Verified.seq (unmodified _); intro a
  apply Verified.seq (unmodified _); intro k
  apply Verified.seq (unmodified _); intro t
  apply Verified.seq (unmodified _); intro b
  apply routed
  · exact short_eq _ _ _ _ _ _ _ _ _ _ _ _ _
  · exact unmodified _

variable [Fintype V]
def patch (G : MM.Kernels) (c : ℕ) (v : Axis V) (w : Axis W)
    (C : Finset V) (h : V) (x : Store V K) (D : Finset V)
    (m : V → V) (old new : V → ℤ) (o : W → V → Pulse K) := do
  let z ← paid (Small.Code.solve v C h x D m old new)
  let E ← paid (Small.Code.slab w v univ C o)
  let F ← route G v w C D c m x z E
  let y ← paid (Pulse.ref z.out)
  paid (Pulse.join y F)

theorem patch_eq (G : MM.Kernels) (c : ℕ) (v : Axis V) (w : Axis W)
    (C : Finset V) (h : V) (x : Store V K) (D : Finset V)
    (m : V → V) (old new : V → ℤ) (o : W → V → Pulse K) :
    Verified (patch G c v w C h x D m old new o)
      (External.patch G c v w C h x D m old new o) := by
  unfold patch External.patch
  apply Verified.seq (unmodified _); intro z
  apply Verified.seq (unmodified _); intro E
  apply Verified.seq (route_eq _ _ _ _ _ _ _ _ _ _); intro F
  apply Verified.seq (unmodified _); intro y
  exact unmodified _


end
end FastLDMI.Audit.SheetLease
