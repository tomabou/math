import FastLDMI.Global.Spoke.Visit

/-! # Writing the transpose of the hub shear -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}

def fanOne (a : Axis U) (k : U) (f y : U → K) (i : U) := do
  let v ← Pulse.read y k
  let c ← Pulse.read f i
  let w ← fmul c v
  let r ← equal a i k
  let z ← test r (fun _ => ref 0) (fun _ => Pulse.read y i)
  fadd z w

def shear (a : Axis U) (k : U) (f : U → K) : Engine U K :=
  fun y => tab a (fanOne a k f y)

theorem fanEntry (k i j : U) (f : U → K) :
    fan k f j i = (if i = k then 0 else (1 : Matrix U U K) i j) +
      (if j = k then f i else 0) := by
  by_cases t : j = k
  · subst j
    by_cases m : i = k <;> simp [fan,m,Matrix.one_apply]
  rw [fan,updateRow_ne t,if_neg t,add_zero]
  by_cases m : i = k <;> simp [m,t,Matrix.one_apply,eq_comm]

theorem shear_val (a : Axis U) (k : U) (f y : U → K) :
    (shear a k f y).val = (fan k f)ᵀ *ᵥ y := by
  funext i
  have p : (fan k f)ᵀ i =
      (if i = k then 0 else Star.unitVec K i) + f i • Star.unitVec K k := by
    ext j
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,show (fan k f)ᵀ i j = _ from fanEntry k i j f]
    by_cases b : i = k <;> by_cases r : j = k <;> simp [b,r,Star.delta,Matrix.one_apply,eq_comm]
  rw [mulVec,p,add_dotProduct,smul_dotProduct,Star.unit_dot,smul_eq_mul]
  by_cases m : i = k <;> simp [shear,fanOne,tab_val,test_val,equal,m,Pulse.read,fmul,fadd,Star.unit_dot]

theorem shear_ok (a : Axis U) (k : U) (f : U → K) :
    Press.Computes (4+a.len*29) (fan k f)ᵀ (shear a k f) := by
  intro y
  refine ⟨shear_val ..,tab_le a (n:=25) ?_⟩
  intro i
  simp only [fanOne,bind_time,equal,test_time,ref_time,Pulse.read,fmul,fadd]
  split <;> decide

end
end FastLDMI.Global.Spoke
