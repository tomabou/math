import FastLDMI.Heron.Coordinates

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Heron
open Global.Finder Arms Polar Star Crane Pulse
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq
variable {R : List (V l)} {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}


structure Setup (U X K : Type) where
  C : Crag.Context U X K
  normal : X → K
  pair : X → X
  side : List X

def install (w₀ : Axis U) (D : Axis (V l)) (S : Slots U) (h k p : U)
    (B : Matrix U U K) (q : U → ℤ) (f : U → K)
    (T r : Fin l.length → U) (M : List (V l)) := do
  let u ← headMap D S T
  let H ← group w₀ S h D M
  let a ← majorArms H h M
  let m ← mates D r
  let P ← projection D T
  let d ← dummy D
  let A ← enlarge w₀ D r B
  let o ← Crane.table D H h M u
  let R ← fringe D H
  let g ← promote D f
  let k ← ref k
  let p ← ref p
  let q ← ref q
  let S ← ref S
  let i ← ref (@inl U (Fin l.length))
  let C ← ref (Lagoon.frame S q k p i P d m u A H a)
  ref (Setup.mk C g o R)

def assemble (w₀ : Axis U) (D : Axis (V l)) (S : Slots U) (h k p : U)
    (B : Matrix U U K) (q : U → ℤ) (f : U → K) := do
  let T ← Pulse.vector l
  let r ← prior w₀ S l T
  let M ← order w₀ l S h
  install w₀ D S h k p B q f T r M

def structureOf (D : Axis (V l)) (S : Slots U) (h k p : U)
    (B : Matrix U U K) (q : U → ℤ) (f : U → K)
    (r : Fin l.length → U) (M : List (V l)) : Setup U (V l) K :=
  ⟨context S B q h k p l r M,Crane.lift l f,(table D (star S h l) h M (Crane.hub S l)).val,
    (fringe D (star S h l)).val⟩

include w c t in
theorem install_val (w₀ : Axis U) (D : Axis (V l)) :
    (install w₀ D S h k p B q f l.get r M).val =
      structureOf D S h k p B q f r M := by
  simp only [install,bind_val,ref_val,group_val (c:=c) (w:=w),head_val _ t.toRoster,
    majorArms_val (w:=w),mates_val,projection_val,(dummy_ok D).1,enlarge_val,promote_val]
  rfl

include w in
theorem assembled (o : Roster S h l) (w₀ : Axis U) (D : Axis (V l)) :
    ∃ r M, Plan S h l r ∧ Crown S h l M ∧
      (assemble w₀ D S h k p B q f).val = structureOf D S h k p B q f r M := by
  refine ⟨_,_,prior_ok (w:=w) o w₀,ordered (w:=w) w₀ l,?_⟩
  simp only [assemble,bind_val,Pulse.vector_val]
  exact install_val (w:=w) (c:=ordered (w:=w) w₀ l) (t:=prior_ok (w:=w) o w₀) _ _

end
end FastLDMI.Heron
