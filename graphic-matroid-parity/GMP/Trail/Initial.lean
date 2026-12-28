import GMP.Trail.Walk

/-!
# Initial segments of a path

A predicate closed one step towards the first label holds
on an initial segment. It holds at the terminal label if and
only if it holds throughout.
-/

namespace GMP.Trail

open GMP.Graphic GMP.Search GMP.Panels UMP.HI

variable {V : Type} {p : V → Physical.Code V} {P : V → Prop}
  {i j x y a b : V} {l u v : List (V × V)}

def Initial (p : V → Physical.Code V) (P : V → Prop) :=
  ∀ {x y i}, (p x).2 = some i → (p y).1 = some i → P y → P x

namespace Walk

theorem prior (w : Walk p i l) (closed : Initial p P) {x : V} (prev : (p x).2 = some i)
    (m : y ∈ l.map Prod.snd) (yes : P y) : P x := by
  induction w generalizing x with
  | last e =>
    obtain rfl := List.mem_singleton.mp m
    exact closed prev (congrArg Prod.fst e) yes
  | step e _ ih =>
    refine closed prev (congrArg Prod.fst e) ?_
    rcases List.mem_cons.mp m with rfl|m
    · exact yes
    exact ih (congrArg Prod.snd e) m

theorem finish (w : Walk p i l) (closed : Initial p P) :
    ∃ u a z, l = u ++ [(a,z)] ∧ (P z → ∀ y ∈ l.map Prod.snd, P y) := by
  induction w with
  | last e =>
    refine ⟨[],_,_,rfl,?_⟩
    simp
  | @step i j x e l t ih =>
    obtain ⟨u,a,z,eq,all⟩ := ih
    refine ⟨(i,x)::u,a,z,by rw [eq,List.cons_append],?_⟩
    intro yes y m
    rcases List.mem_cons.mp m with rfl|m
    · exact t.prior closed (congrArg Prod.snd e)
        (show z ∈ l.map Prod.snd by rw [eq]; simp) yes
    exact all yes _ m

end Walk
end GMP.Trail
