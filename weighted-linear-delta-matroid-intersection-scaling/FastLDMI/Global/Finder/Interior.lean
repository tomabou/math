import FastLDMI.Global.Finder.Suffix

/-! # The stored interiors from the exposed component down to an axis -/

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

/-- The current length and top shear may change while the interior persists. -/
structure Frame (V K : Type) where
  area : Finset V
  hub : V
  below : Store V K

def line (i : V) (C : Finset V) (h : V) : Twig V K → List (Frame V K)
  | .point => []
  | .pair .. => []
  | .fork _ _ b a => ⟨C,h,⟨b,a⟩⟩ ::
    line i (Meter.group C b.m (b.m i)) (b.m i) (a (b.m i))

def path (C : Finset V) (x : Store V K) (i : V) :=
  line i (Meter.group C x.m (x.m i)) (x.m i) (x.nodes (x.m i))

theorem path_trim (C D : Finset V) (x : Store V K) (i : V) :
    path C (Prune.trim D x) i = path C x i := by
  unfold path
  simp only [Prune.trim,Prune.record]
  split
  · cases x.nodes (x.m i) <;> rfl
  rfl

theorem path_tree (C : Finset V) (h i : V) (q : V → ℤ) (t : Twig V K) :
    path C (Small.tree h q t) i = line i C h t := by
  have eq : Meter.group C (fun _ => h) h = C := by ext; simp [Meter.group]
  simp only [path,Small.tree,eq]

end Path

end
end FastLDMI.Global.Finder
