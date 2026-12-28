import GMP.Correction.Bulletin
import GMP.Plugs.Uniform

/-! # Obtaining one physical face, using the actual slot -/

namespace GMP.Press

open GMP.Cost GMP.Panels GMP.Panels.Commit GMP.Queries GMP.Near.Fixed GMP.Plugs
open GMP.Panels.FrozenChart

variable {W : Type} {ask : Plugs.Get W} {c d i q : ℕ}
  {a : Bool} {v : Plugs.Source W} {U : Plugs.Store} {g : Dispatch.Advance}

abbrev Kit (W : Type) := Plugs.Source W × Plugs.Store

def first (u : Units) (i : ℕ) : Plugs.Cache :=
  (((true,i),u),((false,0),0,0),0,0)

def takeOne (z : Kit W × Bool × ℕ × Units) : Units :=
  Plugs.select (((z.1.1.1.2.2.2,z.1.2),first z.2.2.2 z.2.2.1),z.2.1,true,z.2.2.1)

def record (ask : Plugs.Get W) (z : Kit W × Bool × ℕ) : Run (Kit W × Axis.Face) :=
  Cost.bind (frame (primeOne ask) ((z.1.2,z.2),z.1.1,true,z.2.2)) fun r =>
  let kit := (r.2.1,r.1.1)
  let a := r.1.2
  Cost.bind (selectCode.run (((kit.1.1.2.2.2,kit.2),first r.2.2 a.2),a.1,true,a.2)) fun w =>
    ret (kit,a.2,w)

theorem record_checked (ask : Plugs.Get W) : Checked Bit (record ask) := by
  unfold record first
  certify_cost [primeOne_checked ask,selectCode.check]

def issued (ask : Plugs.Get W) (K : Kit W) (a : Bool) (i : ℕ) :=
  takeOne (K,a,i,(primeOne ask (K.1,true,i)).1.2)

theorem one (cap : ∀ x, (selectCode.run x).2 ≤ q) (a : Bool)
    (eq : (primeOne ask (v,true,i)).1.1 = v) (pay : (primeOne ask (v,true,i)).2 ≤ c) :
    (record ask ((v,U),a,i)).1 = ((v,U),i,issued ask (v,U) a i) ∧
      (record ask ((v,U),a,i)).2 ≤ c + q + 2 := by
  simp only [record,Cost.bind,frame,eq,selectCode.value,ret]
  exact ⟨rfl,by have := cap (((v.1.2.2.2,U),first
    (primeOne ask (v,true,i)).1.2 i),a,true,i); omega⟩

end GMP.Press
