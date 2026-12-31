import Rank2.UniformForest.Sweep

/-! Linear-time conversion from a streamed traversed list to a dense
random-access route. There are no repeated list-index lookups. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


def stack (x : Array α) : List α → Run (Array α)
  | [] => .step x 4
  | a::l =>
    let y := stack (x.push a) l
    ⟨y.val,y.work+9,y.peak⟩

theorem stack_ok (x : Array α) (l : List α) :
    Post (stack x l) (9*l.length+4) 0 (fun y => y.toList = x.toList ++ l) := by
  induction l generalizing x with
  | nil => exact ⟨by simp [stack,Run.step],le_rfl,le_rfl⟩
  | cons a l ih =>
    refine ⟨?_,?_,(ih (x.push a)).peak⟩
    · simpa [stack] using (ih (x.push a)).val
    · simp only [stack,List.length_cons]
      have := (ih (x.push a)).work
      omega

def storeList (n : ℕ) (l : List α) (h : l.length = n) : Run (Vector α n) :=
  let u := Array.mkEmpty n
  let t := stack u l
  have he : t.val.size = n := by
    simpa [t,u,h] using congrArg List.length (stack_ok u l).val
  ⟨⟨t.val,he⟩,n+t.work+6,t.peak⟩

theorem storeList_ok (n : ℕ) (l : List α) (h : l.length = n) :
    Post (storeList n l h) (10*n+10) 0 (fun t => t.toList = l) := by
  let u := Array.mkEmpty (α:=α) n
  have ht := stack_ok u l
  refine ⟨?_,?_,ht.peak⟩
  · simpa [storeList,u,Vector.toList] using ht.val
  · change n+(stack u l).work+6 ≤ _
    have := ht.work
    omega

end Rank2.UniformForest
