import Rank2.OnlineLocal.InitialIndex
import Rank2.Internal.PermitLook
import Rank2.Cued.Desk

/-! When a separately compiled procedure takes a wire as a value,
pass a shared type descriptor. Its two children have equal descriptors,
so one pointer pair per level suffices. The abstract comparison tree
itself is never evaluated to compute a descriptor. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Block
open Online Local
variable {m n h b : ℕ}

structure Descriptor where
  val : Wire
  cost : Run Unit

def vertex (n : ℕ) := Both (Point n) (Table (Fin n) (Addr (Fin n)))

def layers (n : ℕ) : ℕ → Descriptor
  | 0 => ⟨Both (vertex n) Flag, .step () 12⟩
  | h+1 =>
    let t := layers n h
    ⟨Both (vertex n) (Both t.val t.val),chain t.cost (fun _ => .step () 12)⟩

theorem layers_val (m n h b : ℕ) : (layers n h).val = (part m h b).Bank n := by
  induction h generalizing b with
  | zero =>
    by_cases hp : b < 2*m
    · rw [occupied hp];rfl
    rw [padding hp];rfl
  | succ h ih =>
    rw [full (show 2^(h+1)=_ from rfl)]
    change Both (vertex n) (Both (layers n h).val (layers n h).val) =
      Both (vertex n) (Both ((part m h b).Bank n) ((part m h (b+2^(h+1)/2)).Bank n))
    rw [←ih,←ih]

theorem layers_cost (n h : ℕ) : Charge (layers n h).cost (28*h+12) := by
  induction h with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ h ih =>
    rw [layers]
    exact (Charge.chain (f:=fun _ => Run.step () 12) (b:=12) ih (Charge.step _ _)).weaken (by omega)

def indexWire (m : ℕ) : Descriptor :=
  let r := root m
  let u := layers (2*m) r.val.1
  ⟨u.val,chain r fun _ => u.cost⟩

theorem indexWire_val (m : ℕ) : (indexWire m).val = Lens.Index m := by
  simp only [indexWire,root_value]
  exact layers_val m _ _ 0

theorem indexWire_cost (m : ℕ) : Charge (indexWire m).cost (3*toll m) := by
  unfold indexWire
  apply Charge.weaken (u:=2*price (2*m)+(28*(root m).val.1+12)+16)
  · exact Charge.chain (f:=fun _ => (layers (2*m) (root m).val.1).cost) (b:=28*(root m).val.1+12) (root_cost m) (layers_cost _ _)
  rw [root_value]
  have := height m
  unfold toll price;omega

def stateWire (d m : ℕ) : Descriptor :=
  let u := indexWire m
  let V := u.val
  let G := Table (Line m) Scalar
  let T := Table (Fin (2*m)) (Table (Fin (2*m)) (Addr (Fin (2*m))))
  let F := Both (Both (Point d) (Both (Mat (Line m) (Line m)) (Mat (Line m) (Fin 2))))
      (Both (Both G G) T)
  ⟨Both F (Both V V),chain u.cost fun _ => .step () 48⟩

theorem stateWire_val (d m : ℕ) : (stateWire d m).val = Round.State d m := by
  simp only [stateWire,indexWire_val]

theorem stateWire_cost (d m : ℕ) : Charge (stateWire d m).cost (3*toll m+64) :=
  Charge.chain (f:=fun _ => Run.step () 48) (b:=48) (indexWire_cost m) (Charge.step _ _)

end Rank2.OnlineLocal.Block
