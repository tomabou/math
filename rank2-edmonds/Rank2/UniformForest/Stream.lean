import Rank2.UniformForest.Navigation
import Rank2.Forest.Prepared
import Mathlib.Data.List.OfFn

/-! O(1) indexed lists. The proof talks about the list of all elements,
while the executor generates only a visited prefix. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


structure Stream (α : Type) where
  size : ℕ
  get : Fin size → α

namespace Stream

def items (s : Stream α) := List.ofFn s.get
def one (a : α) : Stream α := ⟨1,fun _ => a⟩
def add (s t : Stream α) : Stream α := ⟨_,Fin.append s.get t.get⟩

@[simp] theorem items_one (a : α) : (one a).items = [a] := by
  simp [one,items,List.ofFn_succ]

@[simp] theorem items_add (s t : Stream α) : (add s t).items = s.items ++ t.items :=
  List.ofFn_fin_append ..

def twice (s : Stream α) (l r : α → β) : Stream β where
  size := s.size*2
  get i :=
    let j : Fin s.size := ⟨i.val/2,by omega⟩
    if i.val%2=0 then l (s.get j) else r (s.get j)

@[simp] theorem items_twice (s : Stream α) (l r : α → β) :
    (twice s l r).items = s.items.flatMap (fun a => [l a,r a]) := by
  unfold twice items
  simp only [List.ofFn_mul,List.flatMap_def,List.map_ofFn]
  congr 2
  funext i
  simp only [List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Fin.val_succ,
    Nat.mul_mod_left,Nat.add_mod,Nat.mod_mod,Nat.zero_add,
    Nat.add_zero,reduceCtorEq,Nat.mod_succ,↓reduceIte,Function.comp_apply]
  congr 4
  · omega
  · apply Fin.ext
    change (i.val*2+1)/2 = i.val
    omega

@[macro_inline] def seek {f : α → Code A Flag} (s : Stream α)
    (v : ∀ i, EC (f i) c b) (hc : b+16 ≤ c) :
    EF (Large.Flow.seek f s.items) c 1 := by
  refine (spanLoop s.get (P:=fun l => EF (Large.Flow.seek f l) c 1)
    (fun _ => EF.ret none)
    (fun i l ih => ?_) _ le_rfl).relabel (by rw [suffix_all];rfl)
  exact (EF'.test (view:=id) (v i) (fun _ => EF.ret (some i)) (fun _ => ih ())
    (by omega)).pad

@[macro_inline] def first {f : α → Code A Flag} (s : Stream α)
    (v : ∀ i, EC (f i) c b) (hc : b+16 ≤ c) :
    Marks (Flow.first f s.items) id c 1 := Search.first (s.seek v hc)

@[macro_inline] def choose {f : α → Code A Flag} (s : Stream α)
    (v : ∀ i, EC (f i) c b) (hc : b+16 ≤ c) :
    FF (Flow.choose f s.items) c 2 := Search.choose (s.first v hc)

end Stream
end Queue
end Rank2.UniformForest
