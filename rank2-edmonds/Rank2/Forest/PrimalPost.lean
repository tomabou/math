import Rank2.Forest.PrimalInstall

/-! Extending a working-field execution before simulation. The extra
computation may replace the masks and/or the realizing tuple as long
as it certifies a relation stable under extension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Run Code Pencil Polynomial Assembly

variable {n p m d w v : ℕ} {full : Bool} {R : ResultLaw}
    {P : Worker d n p m} {q : Post n p m} {H : ℕ → ℕ} {J : ℕ[X]}

def Adds (full : Bool) (R : ResultLaw) (q : Post n p m) (w : ℕ) (P : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (a : Data n p m K) (y : Report n p m) (x : Fin m → K),
    InputBound g b a → Stage.Bounded g b x → Realization full a y x →
    ∃ z t, Run.Meets (q.run (height g) (a,y,x)) (z,t) w (P.eval (n+p+m+b)) ∧
      R.realizes a z t

def After (full : Bool) (R : ResultLaw) (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ), 0 < n → 0 < p →
    ∃ (q : Post n p m) (w : ℕ), Adds full R q w P ∧
      (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(exponent full ε))

def post (P : Worker d n p m) (q : Post n p m) : Worker d n p m :=
  (Code.pair .snd P).seq q

def postH (H : ℕ → ℕ) (J : ℕ[X]) (n p m b : ℕ) :=
  H b + J.eval (n+p+m+(b+H b))

theorem Strong.append (hP : Strong (law full) P w H) (hq : Adds full R q v J) :
    Does R (post P q) (w+v) (postH H J n p m) := by
  intro K _ _ g b z a hz ha
  obtain ⟨y,x,hw,hs,hx⟩ := hP K g b z a hz ha
  have hr : Meets ((.snd : Code (Ask d n p m) _).run (height g) (z,a)) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ha' : InputBound g (b+H b) a :=
    ⟨ha.1.mono (by omega),ha.2.1.mono (by omega),ha.2.2.mono (by omega)⟩
  obtain ⟨u,t,ht,hu⟩ := hq K g _ a y x ha' (hx.mono (Nat.le_add_left ..)) hs
  exact ⟨u,t,(seq_meets (pair_meets hr hw) ht).weaken (by omega)
    (by unfold postH;omega),hu⟩

theorem plain (full : Bool) (ε : ℝ) : After full (law full) ε := by
  refine ⟨1,0,by norm_num,fun n p m _ _ => ⟨.snd,0,?_,by simp;positivity⟩⟩
  intro K _ _ g b a y x _ _ h
  exact ⟨y,x,⟨rfl,le_rfl,Nat.zero_le _⟩,h⟩

end Rank2.Primal

