import FastLDMI.Blocking.Pipe.Tree.TransportProof

/-! A uniform finite menu of verified matrix kernels. The price parameter is proof data only. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Boarding
namespace Format
variable {N n p m r C k b a G L w t i j u v e s H : ℕ}
   {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}
   {K : Type} [Field K] [DecidableEq K] {ε ξ η σ τ : ℝ}

structure Kit where
  depth : ℕ
  pos : 0 < depth
  kernels : MM.Kernels
  menu : Curve.Menu depth

structure HasRates (z : Kit) (C : ℕ) : Prop where
  core : Power.Rates z.kernels z.depth C
  tiles : Curve.ValidMenu z.pos z.menu C

theorem menu_up {p : 0 < r} {m : Curve.Menu r} (h : Curve.ValidMenu p m C) (v : C ≤ a) :
    Curve.ValidMenu p m a := fun i =>
  ⟨Curve.Verified.mono (h i).columns v,Curve.Verified.mono (h i).pointers v⟩

theorem kit_exists (h : 0 < r) : ∃ z C, z.depth = r ∧ HasRates z C := by
  obtain ⟨θ,c,v⟩ := permits_exist h
  obtain ⟨m,t,y⟩ := Curve.menu_exists h
  obtain ⟨a,b,u,w,e,i,j,l⟩ := v.bounds
  have g : (c : ℝ) ≤ (max c t : ℕ) := by exact_mod_cast le_max_left c t
  exact ⟨⟨r,h,θ,m⟩,max c t,rfl,⟨h,v.price.trans_le (le_max_left ..),a,b,u,w,e,
    i.trans g,j.trans g,l.trans g⟩,menu_up y (le_max_right ..)⟩

def initBase (r p : ℕ) := Curve.coarse (12*r) (p+1) (p+1)
def target (r p : ℕ) := 8*(p+1)*(12*r*(initBase r p).value+1)
def nextBase (r p : ℕ) := Curve.coarse (12*r) (target r p) (target r p)
def scale (r p : ℕ) := 2*(nextBase r p).value
def clamped (G p : ℕ) := min G (p+1)
def want (G p : ℕ) := 8*clamped G p

end Format

end
end FastLDMI.Blocking.Tree
