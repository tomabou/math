import FastLDMI.Global.Concrete.Machine

/-! # Recursive logger restricted by the public decrease test -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Concrete
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical Finder
noncomputable section

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {m i n u N D M B : ℕ} {data : Label m i}
  {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

def Hardware.controller (P : Hardware) {u : ℕ} {data : Label m i}
    (h : Geometry m i N u data) (s : Margin.Settings)
    (e : Equipment m i K) : Bank m i K :=
  let cfg := DTree.Admission.panel K (ordinal (width m i)) (ordinal i) (both m i)
    h.size.pos P.kernels data.M
  ⟨data,cfg,Tier.Readings.pricer cfg (Gliding.Weak.program P.kernels.menu)
    (External.patch P.kernels 4),e.upper,e.lower.complete e.unit,N,u,s.2.2.1,
    P.degree,s.2.2.2.1⟩

/-- Each actual procedure is accompanied by its refinement theorem.
No subroutine is selected from this theorem. -/
abbrev AtSize (x : Hardware) (K : Type) [Field K] [DecidableEq K] (n : ℕ) :=
  ∀ (m i u : ℕ) (data : Label m i) (h : Geometry m i n u data),
    { e : Equipment m i K //
      ∀ s : Spiral.System, x = hardware s → e = reduced (s.program.equipment K m i n u data h) }

abbrev Prior (x : Hardware) (K : Type) [Field K] [DecidableEq K] (N : ℕ) :=
  ∀ n, n < N → AtSize x K n

variable {x : Hardware} (v : x.Valid) (r : Prior x K N)

def invoke (i : ℕ) : TS2.Recursive.Logger i K :=
  if z : (Spiral.testSize N i).out = true then
    let h := geometry i v.positive
    let e := (r (size i) (of_decide_eq_true z) _ _ _ _ h).1
    let p := Spiral.prepare x.degree i
    let t := x.controller h p.out e
    fun a b j => ∃ k, Raw.logger t a b k ∧
      j = (Spiral.testSize N i).ticks + p.ticks + 1 + k
  else fun _ _ _ => False

/-- Reference procedures for the proof of refinement. -/
abbrev verified (s : Spiral.System) (K : Type) [Field K] [DecidableEq K] (N : ℕ) :
    Spiral.Prior (Spiral.fees s.bounds s.threshold) K N :=
  fun n _ => Spiral.build s.bounds s.positive s.sufficient K n

theorem invoke_eq (s : Spiral.System) (a : Prior (hardware s) K N) :
    invoke ⟨s,rfl⟩ a = Spiral.invoke s.plan.q s.positive (verified s K N) := by
  funext i
  unfold invoke Spiral.invoke
  split
  next h =>
    dsimp only
    rw [(a (size i) (of_decide_eq_true h) _ _ _ _ _).2 s rfl]
    have e {n m i u : ℕ} {d : Label m i} (g : Geometry m i n u d)
        (p : Margin.Settings) (q : Equipment m i K) :
        (hardware s).controller g p (reduced q) = clean (s.program.controller g p q) := rfl
    rw [e,logger_eq]
    rfl
  rfl

theorem deterministic (i : ℕ) : (invoke v r i).Deterministic := by
  obtain ⟨s,rfl⟩ := v
  rw [invoke_eq]
  exact Spiral.deterministic _ _ _ _

def source : Tied.Source K := ⟨invoke v r,deterministic v r⟩

theorem source_eq (s : Spiral.System) (a : Prior (hardware s) K N) :
    source ⟨s,rfl⟩ a = Spiral.source s.plan.q s.positive (verified s K N) := by
  unfold source Spiral.source
  congr 1
  exact invoke_eq s a

end
end FastLDMI.Global.Concrete
