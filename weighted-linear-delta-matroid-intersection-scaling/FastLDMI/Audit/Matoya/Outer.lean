import FastLDMI.Audit.Matoya.Agreement
import FastLDMI.ReductionAudit.Stages

/-!
# A native replay of every reduction call

The annotation lemmas discharge every magnitude condition, including
partial sums. Here they are used only in the existence proof. The
driver itself has no skew, optimality, integrality, or bound tests.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open Reduction Reduction.Physical
set_option maxRecDepth 3700
variable {n x y W : ℕ}

open Envelope Scaling.DigitSteps
noncomputable section
variable [Field K] [DecidableEq K] {J : IntegerInput n x y K} {z : K → Bool}
variable {v : Backend n x y K}

open Whole

def limit (J : IntegerInput n x y K) :=
  ReductionAudit.ceiling (inputSize n x y) (maxWeight J)

set_option maxHeartbeats 780000 in
theorem produce (e : ZeroOracle z) (h : IsSkew J)
    {s : LDMI.Result n x y} {l : Tape (calls v)} (w : outer v J s l) :
    ∃ r, Driver z v J r ∧ r.output.value = s ∧ r.tape = l ∧ r.Fits (limit J) := by
  obtain ⟨ca,cb,cc,cd⟩ := programs e n x y
  obtain ⟨sa,sb,sc,sd⟩ := ReductionAudit.stages h
  obtain ⟨a,p,i,d,ha,u,hd,rfl,rfl⟩ := w
  obtain ⟨r,⟨a₀,rfl,a₁⟩,_⟩ := (ca.exact e sa).mp ha
  obtain ⟨F,rfl⟩ := saved ha
  have h₀ := (Code.limits ha).1
  have b₀ : parityView F.value.2 = problem J := congrArg Prod.snd h₀
  have d₀ : asRat F.value.1 = Skew.augment (asRat J) := congrArg Prod.fst h₀
  change (back K n x y).Exec (asRat F.value.1,p) d at hd
  rw [← d₀] at sd
  obtain ⟨d,⟨d₁,rfl,d₂⟩,_⟩ := (cd.exact e (sd p)).mp hd
  change pass v (parityView F.value.2) p i at u
  obtain ⟨j,⟨b,t,k,c,hb,⟨g,hg,rfl⟩,hc,rfl,rfl⟩,rfl⟩ := u
  let P := parityView F.value.2
  let one := unit F.value.2
  have one_val : ((one.value.1 : ℚ),parityView one.value.2) = (1,P) := by
    have q : one.value = ((1:ℤ),F.value.2) := (eval_spec (Reduction.Signed.one _) F.value.2).1
    rw [q]
    simp only [Int.cast_one]
    rfl
  change (shape K n x y).prepare.code.Exec ((one.value.1 : ℚ),parityView one.value.2) b at hb
  rw [one_val] at hb
  rw [← b₀] at sb
  obtain ⟨u,⟨b₁,rfl,b₂⟩,_⟩ := (cb.exact e sb).mp hb
  have q : Valid P (maxWeight J) := by rw [show P = problem J from b₀]; exact valid h
  obtain ⟨G,rfl⟩ := prepared q hb
  rw [← one_val] at b₁
  change execute (reservedScript v) (payload (Reduction.Signed.rational G.value.2)) t g at hg
  rw [payload_rational] at hg
  obtain ⟨c,⟨c₁,rfl,c₂⟩,_⟩ := (cc.exact e (sc _)).mp hc
  refine ⟨⟨F,one,G,t,g,c,d⟩,?_,rfl,rfl,?_⟩
  · exact ⟨a₀,rfl,b₁,hg,c₁,d₁⟩
  · exact ⟨a₁,b₂,c₂,d₂⟩

end
end FastLDMI.Audit.Matoya
