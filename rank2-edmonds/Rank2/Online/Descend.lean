import Rank2.Online.Flow

/-! Induction under a thunk. The motive is a type family, so it can
mention a noncomputable logical source program without evaluating it.
Only a branch which invokes the recursive thunk builds the next step. -/
set_option autoImplicit false
universe u v
namespace Rank2.Online

def descend {P : ℕ → Sort u} (z : Unit → P 0)
    (s : ∀ i, (Unit → P i) → P (i+1)) : ∀ i, P i
  | 0 => z ()
  | i+1 => s i fun _ => descend z s i

def descendList {I : Type v} {P : List I → Sort u} (z : Unit → P [])
    (s : ∀ i l, (Unit → P l) → P (i::l)) : ∀ l, P l
  | [] => z ()
  | i::l => s i l fun _ => descendList z s l

def descendTree {I : Type} {P : Tree I → Sort u} (z : Unit → P .nil)
    (leaf : ∀ i v, P (.leaf i v))
    (s : ∀ k l r, (Unit → P l) → (Unit → P r) → P (.fork k l r)) :
    ∀ t, P t
  | .nil => z ()
  | .leaf i v => leaf i v
  | .fork k l r =>
    s k l r (fun _ => descendTree z leaf s l) (fun _ => descendTree z leaf s r)

namespace EC

/-- A finite loop. Its additive allowance makes the cost of a possibly
empty body explicit. A lower bound on old work can absorb that allowance. -/
@[macro_inline] def loop {A : Wire} {I : Type} {p : I → Code A A} {c b : ℕ}
    (e : ∀ i, EC (p i) c b) (l : List I) :
    EC (Code.loop p l) c (l.length*(b+1)+1) :=
  descendList (P:=fun s => EC (Code.loop p s) c (s.length*(b+1)+1))
    (fun _ => by rw [Code.loop,List.length_nil,Nat.zero_mul];exact EC.arg)
    (fun i s ih => by
      rw [Code.loop,List.length_cons,Nat.succ_mul]
      exact ((e i).seq (ih ())).mono le_rfl (by omega)) l

end EC
end Rank2.Online
