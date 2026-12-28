import GMP.Panels.Schedule.Compile

namespace GMP.Panels.Kernel

open GMP.Cost GMP.Reduction.ArrayCode GMP.Search GMP.Shell


theorem execute_sound {U S : Type} {g : Feed → Run Ready}
    {b : Routine Bit (U × Pre) S} {q : Supply S → Run Answer}
    {u : U} {z : Feed} {v : Assets} {d : Commit.Draft} {e : Pre} {w : S}
    {result : Answer} {prior cost : ℕ}
    (first : (g z).1 = ((v,d),e)) (paid : (g z).2 ≤ prior)
    (second : (b.run (u,e)).1 = w)
    (correct : (q ((w,v),d)).1 = result) (price : (q ((w,v),d)).2 ≤ cost) :
    (execute g b q (u,z)).1 = result ∧
    (execute g b q (u,z)).2 ≤ prior+(b.run (u,e)).2+cost+2 := by
  rw [execute_eq b first second]
  exact ⟨correct,by dsimp only; omega⟩

end GMP.Panels.Kernel

