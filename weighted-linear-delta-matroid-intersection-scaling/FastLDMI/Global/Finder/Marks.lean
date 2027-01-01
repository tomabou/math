import FastLDMI.Global.Finder.Leap
import FastLDMI.Balance.Crown

/-! # The part of an old root-to-leaf path below the deepest true mark -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Finder
open Polar Arbor
noncomputable section

namespace Path
open Stability FastLDMI.Motion Isle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P Q : Arbor.Input V K} {h i j k : V} {L M N : Matrix V V K}
    {C D E : Finset V} {q : V → ℤ} {f : V → K} {x y z : Store V K}
    {d : FastLDMI.Motion.Decision V K} {a : V → Twig V K} {b : Bed V K} {u l p : ℤ}
    {τ : Twig V K} {n r A : ℕ}

open Small Tower

def quiet (D : Finset V) (s : List (Frame V K)) :=
  s.dropWhile fun a => decide ((a.area ∩ D).Nonempty)

theorem suffix (D : Finset V) (s : List (Frame V K)) : Loss 0 (quiet D s) s :=
  Loss.of_suffix (List.dropWhile_suffix ..)

theorem at_fork (p : (C ∩ D).Nonempty) (h i : V) (q : V → ℤ) (l : ℤ)
    (f : V → K) (x : Store V K) :
    quiet D (path C (Rise.crown h q l f x) i) = quiet D (path C x i) := by
  have t : Rise.crown h q l f x = tree h q (.fork l f x.toBed x.nodes) := rfl
  rw [t,path_tree,line,quiet,List.dropWhile_cons_of_pos (by simp [p])]
  rfl

theorem kept (a : Keep E C x y) (p : i ∈ E) :
    path E x i = path C y i := by
  obtain ⟨g,_,v,d⟩ := a i p
  change line _ (part E x.m _) _ _ = line _ (part C y.m _) _ _
  rw [d,v,g]

theorem kept_rank (a : Keep E C x y) (p : i ∈ E) (s : E ⊆ C) (n : ℕ) :
    Meter.above n E x i = Meter.above n C y i := by
  refine (Meter.same_scope (B:=0) s p ?_ ?_).1
  · exact fun _ => Balance.equal_at a p
  exact fun _ => Balance.outside a p

end Path

end
end FastLDMI.Global.Finder
