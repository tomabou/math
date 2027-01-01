import FastLDMI.Blocking.Pipe.Tier.LiteDomain

/-! Nonzero summaries on immutable pages. Global tests on a live prefix inspect only one bit per page. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] {T₀ : Finset I}
variable {width depth : ℕ}

variable {s : Domain I}

/-- Support bit, implemented below by enumerating exactly the entries of one page. -/
def lit (U : Finset I) (x : I → K) : Bool := decide (∃ i ∈ U, x i ≠ 0)

@[simp] theorem lit_iff : lit U x = true ↔ Signal U x := by simp [lit,Signal]

theorem no_spot : spot o L x = none ↔ lit L x = false := by
  rw [spot_none]
  simp [lit,Blank]

def light (l : List I) (x : I → K) : Result Bool :=
  ⟨l.any (fun i => decide (x i ≠ 0)), callWith 2+test1+produce 1+
    l.length*(readNode 2+fetch1+test1+test1+pass1)⟩

theorem light_ok (l : List I) (x : I → K) : (light l x).value = lit l.toFinset x := by
  apply Bool.eq_iff_iff.mpr
  simp [light,Signal]

theorem light_bound (l : List I) (x : I → K) :
    (light l x).cost ≤ 16*(l.length+1) := by simp only [light];scalar_charges

structure Report (K : Type) where
  source : Bool
  pages : ℕ → Bool

namespace Report
def ofRow (s : Domain I) (x : I → K) : Report K :=
  ⟨lit s.sources x,fun n => lit (s.tile n) x⟩

def test (r : Report K) (n : ℕ) : Result Bool :=
  ⟨r.source || (List.range n).any r.pages,fields 2+test1+produce 1+callWith 2+
    n*(test1+arith1+fetch1+test1+pass1)⟩

theorem has (g : s.Valid) : Signal (s.remaining n) x ↔
    Signal s.sources x ∨ ∃ j < n, Signal (s.tile j) x := by
  constructor
  · rintro ⟨i,m,e⟩
    rcases (Domain.mem_remaining g).mp m with m|⟨k,t⟩
    · exact .inl ⟨i,m,e⟩
    exact .inr ⟨_,k,i,Domain.tile_of g t,e⟩
  rintro (⟨i,m,e⟩|⟨j,v,i,m,e⟩)
  · exact ⟨i,mem_union_left _ m,e⟩
  exact ⟨i,(Domain.mem_remaining g).mpr (.inr
    ⟨(Domain.tile_band m).trans_lt v,(mem_inter.mp m).2⟩),e⟩

theorem test_ok (g : s.Valid) (n : ℕ) (x : I → K) :
    ((ofRow s x).test n).value = lit (s.remaining n) x := by
  apply Bool.eq_iff_iff.mpr
  simp [ofRow,test,has g]

theorem test_bound (r : Report K) (n : ℕ) :
    (r.test n).cost ≤ 16*(n+1) := by simp only [test];scalar_charges

end Report

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

