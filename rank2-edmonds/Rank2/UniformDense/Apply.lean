import Rank2.UniformDense.Rational
import Rank2.Dense.Apply

/-! Handoff to a supplied width-two program. The costs of preparing
the dense data and handing off the three tables are uniform. The cost
of constructing the supplied solver is a separate question. -/
set_option autoImplicit false
namespace Rank2.UniformDense
open Audit.Dense Polynomial Synth
variable {n p m : ℕ} {K : Type} [Field K] [DecidableEq K] {v : Input K n p m}
    {q : Solver n p m} {full : Bool} {h h' : K → ℕ}

def emptyMask (m : ℕ) : Run (ℕ × Support m) :=
  pass (fill fun _ : Fin m => .step false 2) fun z => .step (0,z.get) 6

theorem emptyMask_ok (m : ℕ) :
    Run.Meets (emptyMask m) (0,fun _ => false) (15*m+19) 0 := by
  have h₀ : Post (.step false 2) 2 0 (fun x => x=false) := ⟨rfl,le_rfl,le_rfl⟩
  have hf := fill_ok fun _ : Fin m => h₀
  have he := funext hf.val
  exact ⟨congrArg (Prod.mk 0) he,by
    change (fill _).work + 4 + 6 ≤ _
    exact (Nat.add_le_add_right (Nat.add_le_add_right hf.work 4) 6).trans
      (by unfold fillW;omega),max_le hf.peak le_rfl⟩

/-- Dimension tests precede any factor work. Nine extra steps on
handoff cover reading and passing the three handles and entering q. -/
def launch (q : Solver n p m) (h : K → ℕ) (v : Input K n p m) : Run (ℕ × Support m) :=
  tick 7 <| if n=0 ∨ p=0 then emptyMask m
    else pass (native h v) fun z => tick 9 (q.run h (decode z))

def launchW (n p m : ℕ) := 700*(m*n*p) + 240*extent n p m

theorem launch_same (q : Solver n p m) (v : Input K n p m) :
    Same (launch q h v) (launch q h' v) := by
  unfold launch
  apply Same.tick
  split
  · exact Same.refl _
  apply (native_same v).pass
  intro y
  obtain ⟨he,ht⟩ := q.run_same h h' (decode y)
  exact (show Same _ _ from ⟨he,ht⟩).tick 9

theorem launch_ok (hp : Promise 2 (buffers v))
    (hq : ∀ x : Data n p m K, Answers full x (q.run h x) q.longest) :
    Ordered full (buffers v) (launch q h v).val ∧
      (launch q h v).work ≤ launchW n p m + q.longest := by
  obtain ⟨hx,ht⟩ := native_correct hp
  unfold launch
  split
  next he =>
    have h₀ := emptyMask_ok m
    constructor
    · change Ordered full _ (emptyMask m).val
      rw [h₀.1]
      let x := decode (native (fun _ => 0) v).val
      obtain ⟨hr,_,hs⟩ := (Assembly.empty 0 m he full).1 K x
      exact hx.ordered hr fun h => ⟨(hs h).1,(hs h).2,(hs h).1.first_empty he⟩
    change 7+(emptyMask m).work ≤ _
    have := h₀.2.1
    unfold launchW extent
    omega
  next he =>
    have hs := native_same (h:=h) (h':=fun _ => 0) v
    have hv : Represents (buffers v) (decode (native h v).val) := hs.val.symm ▸ hx
    obtain ⟨hr,hw,hq⟩ := hq (decode (native h v).val)
    refine ⟨hv.ordered hr hq,?_⟩
    change 7+((native h v).work+4+(9+(q.run h (decode (native h v).val)).work)) ≤ _
    have ht := hs.work.le.trans ht
    unfold launchW nativeW extent at *
    omega

variable {z : Input ℚ n p m} {P : ℕ[X]}

theorem launch_peak (hp : Promise 2 (buffers z))
    (hq : ∀ x : Data n p m ℚ, (q.run bits x).peak ≤ P.eval (inputLength x)) :
    (launch q bits z).peak ≤ (wrap P).eval (length (buffers z)) := by
  unfold launch
  split
  next he => exact (emptyMask_ok m).2.2.trans (Nat.zero_le _)
  next he =>
    obtain ⟨hm,hs⟩ := native_rational hp
    have hu := peak_bound P hs.short
    rw [Audit.Dense.guard,ite_eq_right he] at hu
    exact (max_le_max hm.2.2 (hq _)).trans hu

end Rank2.UniformDense
