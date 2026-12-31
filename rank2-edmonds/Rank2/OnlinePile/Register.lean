import Rank2.OnlinePile.Limit

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}

open Circuit.Job Forest.Retry

structure Initial (m p : ℕ) where
  data : Total m p
  road : UniformForest.Road m
  old : Rules m p

structure Initial.Ok (l : Rules m p) (u : ℕ) (jobs : List (Work A m p))
    (v : Initial m p) : Prop where
  status : Summary jobs v.data
  fits : v.road.Fits (footprint jobs)
  letters : v.old = locked u l (tests jobs)
  width : v.old.length ≤ 2*u

def register (l : Rules m p) (u : ℕ) (j : Jobs A m p c t) : Run (Initial m p) :=
  let s := summarize j
  let r := describe s.val.active
  let t := trim u l s.val.rules
  .step ⟨s.val,r.val,t.val⟩ (s.work+r.work+t.work+48)

theorem registered (l : Rules m p) (u : ℕ) (j : Jobs A m p c t) :
    Initial.Ok l u (Jobs.view j) (register l u j).val ∧
    (register l u j).work+16 ≤ 16384*(m+u+volume (Jobs.view j)+1) := by
  have h := summary j
  have e := described (summarize j).val.active
  have a := trim_ok u l (summarize j).val.rules
  refine ⟨⟨h.1,?_,?_,?_⟩,?_⟩
  · rw [←h.1.active];exact e.val
  · exact a.1.trans (by rw [h.1.tests_eq])
  · exact (congrArg List.length a.1).le.trans a.2.2
  · exact (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add h.2 e.work) a.2.1) 48) 16).trans (by omega)

end Rank2.OnlinePile

