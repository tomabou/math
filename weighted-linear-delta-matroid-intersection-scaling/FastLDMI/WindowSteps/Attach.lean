import FastLDMI.WindowSteps.Weld
import FastLDMI.WindowSteps.Service
import FastLDMI.WindowSteps.Node

/-! Only a positive box needs a forest or any new table. Its capsule and actual reindexing are forwarded to the entry of weld. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq V] [Field K]

def addForest (v : Axis V) (C : Finset V) (p : View V U K) : Trace (Store V K) := do
  let i ← pass (axis v)
  let s ← pass C
  let a ← pass p
  call (.forest i.get s a.decode)

theorem addForest_eq (v : Axis V) (C : Finset V) (p : View V U K) :
    let y := Cells.forest v C p.decode
    (addForest v C p).value = y.value ∧ (addForest v C p).cost = y.cost + 12 := by
  refine ⟨rfl,?_⟩
  simp only [addForest,bind_cost,pass_cost,pass_value,call_cost,Call.run,Handle.get]
  omega

def join {k : ℕ} (v : Axis V) (b : Axis (Fin k)) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (x y : Store V K)
    (c : Session.Capsule (Fin k) K) : Trace (Store V K) := do
  let i ← move (axis v)
  let j ← pass (axis b)
  let f ← pass e
  let a ← pass g
  let s ← move C
  let u ← move x
  let w ← move y
  let d ← pass c
  jump
  let q ← weld i.get j.get h f a s u w d
  jump
  put q

theorem join_eq {k : ℕ} (v : Axis V) (b : Axis (Fin k)) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (x y : Store V K)
    (c : Session.Capsule (Fin k) K) :
    let z := join v b h e g C x y c
    let r := Tiles.weld v b h e g C x y c
    z.value = r.value ∧ z.cost = r.cost + 23 := by
  have d := weld_eq v b h e g C x y c
  rw [← d]
  refine ⟨rfl,?_⟩
  simp only [join,bind_cost,move_cost,move_value,pass_cost,pass_value,
    put_cost,jump_cost,Handle.get,measured]
  omega

def positive (v : Axis V) (C : Finset V) (p : Ship.Packet V K) (z : Store V K)
    (h : 0 < p.box.n) : Trace (Store V K) := do
  let r ← read p.answer
  let u ← read r.2
  let x ← read u.1
  let c ← read u.2
  let e ← read p.box.into
  let g ← read p.box.out
  let i ← capture e g x
  let y ← addForest v C i
  let a ← order p.box.n
  join v a.get h g e C z y c

theorem positive_eq (v : Axis V) (C : Finset V) (p : Ship.Packet V K) (z : Store V K)
    (h : 0 < p.box.n) :
    let t := positive v C p z h
    let r := Tiles.attachTo v C p z
    t.value = r.value ∧ 4 + t.cost = r.cost := by
  rw [Tiles.attachTo,dif_pos h]
  refine ⟨rfl,?_⟩
  simp only [positive,bind_cost,read_cost,read_value,(capture_eq ..).1,(capture_eq ..).2,
    (order_eq ..).1,(order_eq ..).2,(addForest_eq ..).1,(addForest_eq ..).2,
    (join_eq ..).2,Tiles.small,Boxes.Box.ax,Boxes.order]
  change _ = _ + 60
  omega

end
end FastLDMI.WindowSteps

/-! The short return emits exactly two loads, one comparison, its branch, and the result store. It performs no subroutine call. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq V] [Field K]

def attachTo (v : Axis V) (C : Finset V) (p : Ship.Packet V K)
    (z : Store V K) : Trace (Store V K) := do
  let t ← sizeCheck p
  match t with
  | .isFalse _ => put z
  | .isTrue h => positive v C p z h

theorem empty_log (v : Axis V) (C : Finset V) (p : Ship.Packet V K) (z : Store V K)
    (h : ¬0 < p.box.n) :
    (attachTo v C p z).log =
      [.step .load,.step .load,.step .compare,.step .branch,.step .store] := by
  have d : (sizeCheck p).value = .isFalse h := Subsingleton.elim _ _
  rw [attachTo,bind_log,d]
  rfl

theorem attach_eq (v : Axis V) (C : Finset V) (p : Ship.Packet V K) (z : Store V K) :
    measured (attachTo v C p z) = Tiles.attachTo v C p z := by
  by_cases h : 0 < p.box.n
  · have d : (sizeCheck p).value = .isTrue h := Subsingleton.elim _ _
    have t := positive_eq v C p z h
    apply measured_eq
    · rw [attachTo,bind_value,d]
      exact t.1
    rw [attachTo,bind_cost,d]
    exact t.2
  have d : (sizeCheck p).value = .isFalse h := Subsingleton.elim _ _
  apply measured_eq
  · rw [attachTo,bind_value,d,Tiles.attachTo,dif_neg h]
    rfl
  rw [Trace.cost,empty_log v C p z h,Tiles.attachTo,dif_neg h]
  rfl

end
end FastLDMI.WindowSteps

/-! Ordered table-producing calls, including the precise block program at children and the matrix and capsule used by the final repair. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq V] [Field K]

theorem layer_calls (v : Axis V) (k : ℕ) (C : Finset V) (l : ℤ) (f : V → K)
    (b : Bed V K) (a : V → Twig V K) :
    let m : Call _ := .vector v b.m
    calls (layer v (k+1) C l f b a) =
      [.sub (.vector v f),.sub m,.sub (.vector v b.q),
        .sub (.cross v C m.run.value b.B),.sub (.children v C m.run.value k a)] := by
  have d : calls (pred (k+1)) = [] := rfl
  have t : (pred (k+1)).value = k := rfl
  simp only [layer,emitBed,emitFork,vector,calls_bind,calls_move,calls_read,calls_put,
    calls_allocate,calls_pure,calls_one,d,t,bind_value,call_value,read_value,move_value,
    put_value,Handle.get,List.nil_append,List.append_nil,List.cons_append]

theorem weld_calls {k : ℕ} (v : Axis V) (b : Axis (Fin k)) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (x y : Store V K) (c : Session.Capsule (Fin k) K) :
    calls (weld v b h e g C x y c) = [.sub (.overlay v C x.m y.m),
      .sub (.overlay v C x.q y.q),.sub (.overlay v C x.nodes y.nodes),
      .sub (.matrix v b h e g C x.B y.B c)] := by
  simp only [weld,overlay,repair,emitBed,emitStore,calls_bind,calls_move,calls_read,calls_put,
    calls_allocate,calls_pure,calls_one,read_value,move_value,Handle.get,
    List.nil_append,List.append_nil,List.cons_append]

theorem attach_calls (v : Axis V) (C : Finset V) (p : Ship.Packet V K) (z : Store V K)
    (h : 0 < p.box.n) :
    let y : Call _ := .forest v C (Tiles.small p)
    calls (attachTo v C p z) = .sub y ::
      calls (weld v p.box.ax h p.box.out p.box.into C z y.run.value p.answer.2.2) := by
  have d : (sizeCheck p).value = .isTrue h := Subsingleton.elim _ _
  have t : calls (sizeCheck p) = [] := rfl
  rw [attachTo,calls_bind,d,t,List.nil_append]
  have u : ∀ n, calls (order n) = [] := fun _ => rfl
  simp only [positive,join,addForest,capture,calls_bind,calls_move,calls_read,calls_put,
    calls_allocate,calls_pass,calls_jump,calls_one,u,bind_value,call_value,
    put_value,read_value,move_value,pass_value,Handle.get,View.decode,Tiles.small,Boxes.Box.ax,
    List.nil_append,List.append_nil,List.cons_append]

end
end FastLDMI.WindowSteps
