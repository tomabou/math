import FastLDMI.TS2.Ordinary.Port

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Ordinary

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

open Genuine
variable {s : Slots U}

theorem seed_ok {T : Table U K} {b : Bool} (f : Firm k T)
    (a : (seed_board K k b).exact T (· ⊆ univ)) :
    Genuine.Valid k T (seed K k b) := by
  refine ⟨seed_board ..,?_⟩
  intro i m
  let j : ↥(seed K k b).indices := ⟨i,m⟩
  obtain ⟨x,z⟩ := a.exists_arm j
  refine ⟨x,z,fun r => ?_⟩
  by_cases n : i = k
  · have e := (seed_board K k b).empty i m |>.mpr n
    change proposal k T (· ⊆ univ) ((seed K k b).pick i) x at z
    rw [e] at z
    change _ ↔ r ⬝ᵥ Star.unitVec K i ≠ 0
    rw [Star.dot_unit,n,f.empty_read z]
  refine a.leading j x z r ?_
  rintro ⟨l,u,_⟩
  change (if i = k then 0 else 1 : ℕ) < (if l.val = k then 0 else 1) at u
  rw [if_neg n] at u
  split at u <;> omega

theorem pair (z : Glue.Bud C h q L X)
    (v : Alt P.mat) (d : Honest P) (p : Arbor.Pair P C h q L M A) :
    Done P C h q L X := by
  refine ⟨z.off,?_⟩
  intro U _ _ e s k m
  rw [z.read s m]
  exact seed_ok (embedded v d (p.face v) s m) (Finder.paired s m v d p)

theorem point (z : Glue.Bud C h q L X)
    (v : Alt P.mat) (d : Honest P) (p : OrdinaryPoint P C h L) :
    Done P C h q L X := by
  refine ⟨z.off,?_⟩
  intro U _ _ e s k m
  rw [z.read s m]
  exact seed_ok (embedded v d (p.face v q) s m) (Finder.terminal s m v d p)

end Ordinary

end
end FastLDMI.TS2
