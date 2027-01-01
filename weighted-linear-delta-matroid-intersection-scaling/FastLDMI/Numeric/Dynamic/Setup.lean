import FastLDMI.Numeric.Dynamic.Numbers

/-!
# Executing the choice of parameters

The size-dependent settings are all calculated from the dimension.
The parameters D and C are the two fixed construction constants.
-/

namespace FastLDMI.Numeric.Dynamic.Margin

open Machine Dispatch Scaling

abbrev Settings := ℕ × ℕ × ℕ × ℕ × ℕ

def parameters (n D C v : ℕ) : Settings :=
  let M := ceiling n v
  let u := ceiling n M
  let R := C*(counter n v).2
  let ρ := roof n D v
  (M,u,R,ρ,threshold R ρ u)

def setup (n D C : ℕ) : Prog (parameters n D C) :=
  let M := ceilingCode n
  let u := M.seq M
  let R := Prog.times (literal ℕ C) (counterCode n).snd
  let ρ := roofCode n D
  let z := Prog.times (Prog.low 8) (R.times ρ)
  let Q := Prog.times (Prog.times (Prog.low 256) z) u
  M.pair (u.pair (R.pair (ρ.pair Q)))

variable {n D C : ℕ}

theorem setup_size (n D C : ℕ) : (setup n D C).bound ≤ 1000*(1+D+C)*(n+1) := by
  simp only [setup,Prog.times,Prog.pair,Prog.seq,Prog.atom,Prog.low,literal_size,
    Prog.snd,Prog.right,ceilingCode,counterCode,roofCode,Prog.forward,Prog.branch,
    Prog.cast,Prog.plus,Prog.le,Prog.lt,power_size,Prog.left,Prog.fst]
  ring_nf
  omega

structure Chosen (n D C : ℕ) (out : Settings) : Prop where
  size : out.1^2 ≤ 4*n
  ratio : out.2.2.1 = C*bits n
  roof : out.2.2.2.1 ^ D ≤ 2^D*n
  bound : Config n out.1 out.2.1 out.2.2.1 D out.2.2.2.1
  cut : out.2.2.2.2 = threshold out.2.2.1 out.2.2.2.1 out.2.1
  rate : Rate out.1 out.2.2.2.2 out.2.1 (slack out.2.2.1 out.2.2.2.1)

theorem setup_run (pos : 0 < n) (degree : 0 < D) (constant : 2 ≤ C) :
    let result := eval (setup n D C) n
    Chosen n D C result.out ∧ result.ticks ≤ 1000*(1+D+C)*(n+1) := by
  refine ⟨?_,((setup n D C).time_le n).trans (setup_size _ _ _)⟩
  change Chosen n D C (parameters n D C n)
  obtain ⟨cov,size,le⟩ := ceiling_spec pos le_rfl
  have mpos : 0 < ceiling n n := by
    by_contra! e
    simp [show ceiling n n = 0 by omega] at cov
    omega
  obtain ⟨large,small,_⟩ := ceiling_spec mpos le
  obtain ⟨enough,cap⟩ := roof_spec pos degree
  have ratio : 2 ≤ C*(counter n n).2 := by
    rw [counter_eq]
    exact constant.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have cfg : Config n (ceiling n n) (ceiling n (ceiling n n))
      (C*(counter n n).2) D (roof n D n) :=
    ⟨pos,cov,ratio,degree,large,small,enough⟩
  exact ⟨size,congrArg (C*·) counter_eq,cap,cfg,rfl,cfg.rate⟩

end FastLDMI.Numeric.Dynamic.Margin
