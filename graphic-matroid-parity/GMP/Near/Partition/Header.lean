import GMP.Near.Partition.Layer

/-!
# Common scalar parameters

The two layers use one physical hierarchy. Its dimensions and the
depth bound are computed once per construction. This also supplies
the bound for every binary search in the cascade.
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Archive GMP.Reduction.ArrayCode

abbrev Header := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Base (k : ℕ) := Near.Source k × Header

def parameters (k : ℕ) (v : Near.Source k × ℕ) : Header :=
  let n := v.1.1.1
  (2*n+1,4*n+1,8*(v.2+1),v.1.1.2.2)

def header {k : ℕ} (s : Near.Source k) := parameters k (s,Time.width s.1.1)

def Base.config {k : ℕ} (b : Base k) : Config := (b.2,b.1.2.1)

def config {k : ℕ} (s : Near.Source k) := Base.config (s,header s)

def Base.R {k : ℕ} (b : Base k) := b.1.1.2.1
def Base.M {k : ℕ} (b : Base k) := b.1.2.2.size

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def parameterFormula (k : ℕ) : Formula F (parameters k) := by fixed_formula

variable (F) in
def measure (k : ℕ) (s : Near.Source k) :=
  Cost.bind (Outer.bits s.1.1) fun t =>
  Cost.bind ((parameterFormula (F := F) k).run (s,t)) ret

theorem checkedMeasure (k : ℕ) : Checked F (fun s => keep s (measure F k s)) := by
  have initial := Outer.checkedBits (F := F) (E := Near.Source k) (.fst (.fst .arg))
  have emit : Checked F (fun z : Near.Source k × ℕ =>
      keep z.1 (Cost.bind ((parameterFormula (F := F) k).run z) ret)) :=
    letKeep (parameterFormula k).check (.value (.split .fst .arg))
  exact .pipe initial emit

end Syntax

variable {k : ℕ} {s : Near.Source k}

theorem setup (h : Near.Ready s) : Setup (config s) := by
  obtain ⟨_,p⟩ := h.chart
  exact ⟨physical p,p.graph,h.base,h.height,h.positive⟩

theorem dimensions (n : ℕ) :
    (2*(4*n+1)+2)*(Rake.rounds n+1) < 2^(Rake.rounds n+10) := by
  let w := Time.width n
  have a : 2*(4*n+1)+2 ≤ 2^(w+4) := by
    have high : 2*n ≤ 2^w := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
    have pos : 0 < 2^w := by positivity
    rw [pow_add]
    omega
  have b : Rake.rounds n+1 < 2^(w+5) := by
    change 8*(w+1)+1 < _
    have := Nat.lt_two_pow_self (n := w)
    rw [pow_add]
    omega
  have upper : w+4+(w+5) ≤ Rake.rounds n+10 := by
    change _ ≤ 8*(w+1)+10
    omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) upper)
  rw [pow_add]
  exact (Nat.mul_le_mul_right _ a).trans_lt (Nat.mul_lt_mul_of_pos_left b (by positivity))

theorem enough (s : Near.Source k) (y : Layer k) :
    Cascade.Enough (y.frame (config s)) (config s).K := dimensions s.1.1

theorem measure_spec (F : Type) [Field F] [DecidableEq F] (k : ℕ) :
    ∃ C : ℕ, ∀ s : Near.Source k, (measure F k s).1 = header s ∧
      (measure F k s).2 ≤ C*(s.1.1+1) := by
  obtain ⟨A,cost⟩ := (parameterFormula (F := F) k).bounded
  refine ⟨A+11,?_⟩
  intro s
  obtain ⟨out,time⟩ := Outer.bits_spec s.1.1
  simp only [measure,Cost.bind,ret,(parameterFormula (F := F) k).value,out]
  refine ⟨rfl,?_⟩
  have v := cost (s,Time.width s.1.1)
  have w := Outer.width_le s.1.1
  rw [Nat.add_mul,Nat.mul_succ A]
  omega

end GMP.Near.Partition
