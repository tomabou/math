import Rank2.Forest.ColumnCurtain

/-! Direct indexing of auxiliary sites by their two line indices.
The region partition means no extra root coordinate must be stored. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
noncomputable section
namespace Rank2.Forest
open Internal Space Matrix Code Run Charge
open scoped Classical

variable {m p h w t : ℕ} {I T J K : Type} [Fintype I] [Fintype T] [Fintype J]
    [Online.Address J] [Field K] [DecidableEq K]
    {A D D' : Wire} {Y Z : Memory m p} {e : I → Line m} {q : T → Line m}
    {l : Stands D Y e} {u : Stands D' Z (Sum.elim e q)} {r : Renovate Y Z e q}
    {g : Gauge K} {x : A K} {C M : Mid m K} {b : Canvas.Display A Y}
    {L : Matrix (Line m) J K} {R : Matrix J (Line m) K}
    {a : Bank A (Line m) J} {c : Bank A J (Line m)}
    {y : Bank A (Line m) (Line m)}

namespace Canvas

def Hit (l : Stands D Y e) (v : Site m) :=
  ∃ j : Y.nodes, v ∈ region l (some j)

abbrev Raster (l : Stands D Y e) := Table (Subtype (Hit l)) Scalar

def projectCell (v : Cells l) : Subtype (Hit l) := ⟨v.2.val,v.1,v.2.property⟩

theorem projectCell_bijective : Function.Bijective (projectCell (l:=l)) := by
  constructor
  · rintro ⟨j,⟨v,hj⟩⟩ ⟨k,⟨w,hk⟩⟩ h
    have hv : v = w := congrArg Subtype.val h
    subst w
    have ht : j = k := Y.cover.unique (in_lines.mp (Finset.mem_product.mp hj).1)
      (in_lines.mp (Finset.mem_product.mp hk).1)
    subst k
    rfl
  · rintro ⟨v,j,hj⟩
    exact ⟨⟨j,⟨v,hj⟩⟩,rfl⟩

def transfer (l : Stands D Y e) : Cells l ≃ Subtype (Hit l) :=
  Equiv.ofBijective _ projectCell_bijective

def samples (l : Stands D Y e) (C : Mid m K) : Raster l K :=
  fun i => C i.val.1 i.val.2

def covered (l : Stands D Y e) (p : Code A (Raster l)) : Display A Y :=
  fun _ i j => if ht : Hit l (i,j) then .atIdx p ⟨(i,j),ht⟩ else .lit false

theorem covered_ok {p : Code A (Raster l)}
    (hp : Meets (p.run (height g) x) (samples l C) 0 0) (hc : Small g h C) :
    Shows g (covered l p) x l C h := by
  rintro (_|j) ⟨i,t⟩ ht
  · simp at ht
  have hv : Hit l (i,t) := ⟨j,ht⟩
  simp only [covered,dite_eq_left hv]
  exact ⟨(atIdx_meets _ hp).weaken (by decide) (Nat.zero_le _),hc _ _⟩

end Canvas

namespace Curtain

def materialize (v : Renovate.Storage Y e) : Curtain Y e :=
  ⟨v.wire,Canvas.Raster (Renovate.load v),Renovate.load v,
    Canvas.covered (Renovate.load v) .arg⟩

end Curtain
end Rank2.Forest
