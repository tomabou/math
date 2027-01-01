import FastLDMI.Audit.Price.Clocked

/-! # Signed ranges on the actual execution, with no auxiliary machine or word-size hypothesis -/

open LDMI
namespace FastLDMI.Audit.Price
open Envelope Reduction Reduction.Physical Whole Global Numeric Numeric.Dispatch History CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ} {m i : ℕ}
    {p : Global.Bank m i K} {q : Core n x y K}
open Global.Concrete
variable {f : Forest (seat n x y q)} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : List (Page q)}
    {v : Vouchers} {k : Prices}

def Safe (J : IntegerInput n x y K) (s : LDMI.Result n x y)
    (f : Forest (seat n x y q)) : Prop :=
  let d := (256*421)*inputSize n x y
  let W := maxWeight J
  q.n ≤ d ∧ Range f d W ∧
    ∃! l, Inner J s f l ∧ segments f = l.map sectionOf ∧ distance f = displacement l

theorem safe (ok : Appropriate n x y q) (h : IsSkew J)
    (r : Body (seat n x y q) J s f) : Safe J s f := by
  obtain ⟨v,k,bank⟩ := ok.coverage
  have size := History.dimension (by decide : 64 ≤ 256) ok.dimension
  obtain ⟨l,a,u⟩ := gather ok h r
  obtain ⟨checked,eq⟩ := a.project
  exact ⟨size,range bank checked size eq,l,⟨a,eq,distance_eq eq⟩,fun _ z => u _ z.1⟩

variable {z : K → Bool} {a : IntegerAlgorithm} {test : ZeroOracle z}
    {r : ExecutionLog a test n x y}

omit [DecidableEq K] in
/-- Read the numerical histories of precisely the public transcript.
The bound includes its measured price displacement. It is not an
assertion that displacement is bounded in terms of the input alone. -/
theorem evaluation (h : IsSkew J) (exec : Evaluates a test J s r) :
    letI := test.equality
    ∃ q : Core n x y K, Appropriate n x y q ∧
      ∃ eq : (compiled a).pages K n x y = seat n x y q,
        let f := rebase eq r.calls
        r.cost = (prepareDims (compiled a).degree n x y).ticks + 1 +
          CallTree.total (v:=seat n x y q) f ∧
        Safe (q:=q) J s f := by
  letI := test.equality
  obtain ⟨q,ok,eq,b,t⟩ := body exec
  exact ⟨q,ok,eq,t,safe ok h b⟩

end
end FastLDMI.Audit.Price
