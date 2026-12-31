import Rank2.OnlineLocal.Trails
import Rank2.Internal.YardList

/-! Bucket headers and next pointers are stored by key.
Each nonempty bucket keeps a pointer and its growing sparse set. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Local.Round
variable {I A B : Type} [Address I] {m : ℕ}

def Memo.fetch (s : Memo I A) (f : I → A) (i : I) : Run A :=
  chain (s.read i) fun r => .step (r.getD (f i)) 4

theorem Memo.fetch_val (s : Memo I A) (f : I → A) (i : I) :
    (s.fetch f i).val = s.table f i := rfl

theorem Memo.fetch_cost (s : Memo I A) (f : I → A) (i : I) :
    Charge (s.fetch f i) (price (Address.span I) + 20) :=
  Charge.chain (s.read_cost i) (Charge.step _ _)

omit [Address I] in
theorem map_update [DecidableEq I] (f : I → A) (i : I) (a : A) (g : A → B) :
    (fun j => g (Function.update f i a j)) = Function.update (fun j => g (f j)) i (g a) := by
  funext j;by_cases h : j=i <;> simp [h]

structure Directory (m : ℕ) where
  start : Memo (Fin m) (ℕ × Bag (Fin m))
  next : Memo (Fin m) ℕ

namespace Directory

def empty (m : ℕ) : Directory m := ⟨Memo.empty ..,Memo.empty ..⟩

def header (_ : Fin m) : ℕ × Bag (Fin m) := (0,Bag.empty _)

noncomputable def spec (s : Directory m) : Yard.Buckets m where
  first i := (s.start.table header i).1
  next := s.next.table fun _ => 0
  start i := (s.start.table header i).2.view

@[simp] theorem spec_empty (m : ℕ) : (empty m).spec = Yard.empty m := by
  simp [spec,empty,header,Yard.empty]

def add (s : Directory m) (i j : Fin m) : Run (Directory m) :=
  chain (s.start.fetch header j) fun r =>
    chain (r.2.put i true) fun t =>
      chain (join (s.start.put j (i.val+1,t)) (s.next.put i r.1)) fun u =>
        .step ⟨u.1,u.2⟩ 8

theorem add_cost (s : Directory m) (i j : Fin m) :
    Charge (s.add i j) (4*price m+92) := by
  let r := (s.start.fetch header j).val
  let t := (r.2.put i true).val
  have H : Charge (s.start.fetch header j) (price m+20) := s.start.fetch_cost _ _
  have F : Charge (r.2.put i true) (price m) := r.2.put_cost _ _
  have L : Charge (s.start.put j (i.val+1,t)) (price m) := s.start.put_cost _ _
  have R : Charge (s.next.put i r.1) (price m) := s.next.put_cost _ _
  rw [show 4*price m+92 = price m+20+(price m+(price m+price m+16+8+16)+16)+16 by omega]
  exact H.chain (b:=price m+(price m+price m+16+8+16)+16)
    (F.chain (b:=price m+price m+16+8+16) ((L.join R).chain (b:=8) (Charge.step _ 8)))

theorem add_spec (s : Directory m) (i j : Fin m) :
    (s.add i j).val.spec = Yard.add s.spec i j := by
  simp only [add,chain,join,Run.step,Memo.fetch_val,spec,Memo.table_put,Yard.add]
  congr 1
  · exact map_update _ _ _ Prod.fst
  · rw [map_update _ _ _ (fun x : ℕ × Bag (Fin m) => x.2.view)]
    simp

end Directory
end Rank2.OnlineLocal
