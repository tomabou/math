import Rank2.UniformForest.Capped

/-! Row-major sparse extraction from the dense register table. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Queue.Compact
open UniformDense OnlineLocal Online
variable {n : ℕ} {α : Type} {f : Fin n → Option α}

structure Plan (f : Fin n → Option α) (l : List (Fin n)) where
  run : Run (List α)
  ok : Post run (l.length*192+16) 0 (fun a => a = l.filterMap f)

def build (f : Fin n → Option α) : Plan f (List.finRange n) := by
  refine rangeLoop n (P:=Plan f) (fun _ => ⟨.step [] 16,rfl,le_rfl,le_rfl⟩) ?_
  intro i l t
  let u := (t ()).run
  exact ⟨⟨match f i with
    | none => u.val
    | some a => a :: u.val,u.work+192,u.peak⟩,by
      have ht := (t ()).ok
      refine ⟨?_,?_,ht.peak⟩
      · dsimp only [u]
        rw [ht.val,List.filterMap_cons]
        cases f i <;> rfl
      · have hw := ht.work
        rw [List.length_cons,Nat.succ_mul]
        dsimp only [u]
        omega⟩

theorem valid (f : Fin n → Option α) :
    Post (build f).run (n*192+16) 0
      (fun a => a=(List.finRange n).filterMap f) := by
  simpa only [List.length_finRange] using (build f).ok

end Rank2.UniformForest.Queue.Compact
