import GMP.Common.Continue
import GMP.Trail.Initial
import GMP.Trail.Follow

/-!
# A direct prefix in a replacement tree
-/

namespace GMP.Trail

open GMP.Search

theorem Walk.leftmost {V : Type} {p : V → Physical.Code V} {P : V → Prop}
    {i x y : V} {l : List (V × V)} (w : Walk p i ((i,x)::l))
    (closed : Initial p P) (m : y ∈ (((i,x)::l).map Prod.snd)) (yes : P y) :
    P x := by
  cases w with
  | last e =>
    obtain rfl := List.mem_singleton.mp m
    exact yes
  | step e t =>
    rcases List.mem_cons.mp m with rfl|m
    · exact yes
    exact t.prior closed (congrArg Prod.snd e) m yes

end GMP.Trail

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix
open GMP.Trail GMP.Search.Names

variable {v w p q : Node n m} {L : Library}
  {l u₁ u₂ : List (Node n m × Node n m)} {r : ℕ → Node n m}

def Stays (i : ℕ) (x : Node n m) (l : List (Node n m × Node n m)) :=
  ∀ z ∈ l, h.exposedHere i z.2 ∧ h.level z.2 = h.level x

def Gone (i : ℕ) (l : List (Node n m × Node n m)) :=
  ∀ z ∈ l, z.2 ∉ h.members i

def BoundaryName (r : ℕ → Node n m) (i : ℕ) (x : Node n m) (b : ℕ) :=
  b = 0 ∨ (b = num (r i) ∧ h.base i + h.level x = h.day i)

theorem Stays.cons {h : FrozenChart G s t k a} (here : h.exposedHere i x)
    (level : h.level y = h.level x) (prev : h.Stays i y l) : h.Stays i x ((v,x)::l) := by
  intro z m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨here,rfl⟩
  exact ⟨(prev z m).1,(prev z m).2.trans level⟩

theorem gone_after (run : Change.Lineage G.matrix s t h.code) (hi : h.family.keep k i)
    (walk : Walk h.code v ((v,y)::l)) (out : y ∉ h.members i) : h.Gone i ((v,y)::l) := by
  intro z m yes
  exact out (walk.leftmost (P := fun a => a ∈ h.members i)
    (fun e f u => h.arc_inside run hi e f u)
    (List.mem_map_of_mem (f := Prod.snd) m) yes)

end GMP.Panels.FrozenChart
