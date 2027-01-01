import FastLDMI.Audit.Mass.Transcript

/-! # Widening a verified interval preserves the exact operands -/

open LDMI
namespace FastLDMI.Audit.Mass
open Envelope Reduction Reduction.Physical Whole Global Numeric Numeric.Dispatch History CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 420000

variable {K : Type} [Field K] [DecidableEq K] {n x y W d T : ℕ} {m i : ℕ}
    {p : Global.Bank m i K} {q : Price.Core n x y K}
open Global.Concrete
variable {f : Forest (Price.seat n x y q)} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : List (Page q)}
    {v : Vouchers} {k : Global.Prices}

variable {a : Command (Raw.machine p)} {r b : ℕ}

theorem enlarge (s : Price.Verified (p:=p) a r) (t : r ≤ b) :
    Price.Verified (p:=p) a b := by
  refine ⟨fun e h => (s.1 e h).trans t,?_,?_⟩
  · intro P ind u h
    obtain ⟨e,f⟩ := s.2.1 P ind u h
    exact ⟨fun i => (e i).trans t,fun i w y => (f i w y).trans t⟩
  intro P ind u δ h
  obtain ⟨d,g,c,e,x⟩ := s.2.2 P ind u δ h
  refine ⟨fun i => (d i).trans t,g,c,e,?_⟩
  intro i
  obtain ⟨j₀,j₁,j₂,j₃,j₄⟩ := x i
  have z := Int.ofNat_le.mpr t
  exact ⟨j₀.trans z,j₁,j₂.trans z,j₃,j₄.trans z⟩

theorem widen {x : Price.Segment p} (s : Price.Enclosed x r) (t : r ≤ b) :
    Price.Enclosed x b :=
  ⟨History.mono s.1 t,History.mono s.2.1 t,s.2.2.1.mono t,
    fun i h => enlarge (s.2.2.2 i h) t⟩

theorem uniform (s : events f r) (t : r ≤ b) : events f b :=
  ⟨fun x h => widen (s.1 x h) t,s.2.1.mono t,
    fun a h => enlarge (s.2.2 a h) t⟩


end
end FastLDMI.Audit.Mass
