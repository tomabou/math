import FastLDMI.Arms.Dag.ExecProbe

/-! # Building all reports over a fixed upper-triangular table -/
open Finset LDMI
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {A L J : Finset I} {φ ψ : I → I}
    {M : I → Symbol I K} {o : Order I} {n : ℕ}
    {T : List (I × I)} {S : List (Script I K)}

inductive ExecSeries (o : Order I) (M : I → Symbol I K) (A : Finset I) :
    Finset I → (I → I) → List (I × I) → Finset I → (I → I) → List (Script I K) → ℕ → Prop
  | nil {L φ} : ExecSeries o M A L φ [] L φ [] (charge (K := K) o [.done])
  | cons {L φ i j R ξ P T J ψ S a b} : ExecProbe o M A L φ i j R ξ P a →
      ExecSeries o M A R ξ T J ψ S b → ExecSeries o M A L φ ((i,j) :: T) J ψ (P :: S)
        (charge (K := K) o [.enter,.enter,.cons,.done]+a+b)

theorem Series.run (v : Series M A L φ T J ψ S) (o : Order I) :
    ∃ n, ExecSeries o M A L φ T J ψ S n := by
  induction v with
  | nil => exact ⟨_,.nil⟩
  | cons p _ ih =>
    obtain ⟨_,q⟩ := p.run o
    obtain ⟨_,r⟩ := ih
    exact ⟨_,.cons q r⟩

theorem ExecSeries.read (v : ExecSeries o M A L φ T J ψ S n) :
    Series M A L φ T J ψ S := by
  induction v with
  | nil => exact .nil
  | cons p _ ih => exact .cons p.read ih

theorem ExecSeries.bound (v : ExecSeries o M A L φ T J ψ S n) :
    n ≤ fee o * (2*nodes S + T.length + 1) := by
  induction v with
  | nil => simpa [nodes] using charge_le (K := K) o [.done] (by simp)
  | cons p _ ih =>
    refine (Nat.add_le_add (Nat.add_le_add (charge_le _ _ (by simp)) p.bound) ih).trans ?_
    simp only [nodes,List.map_cons,List.sum_cons,List.length_cons]
    ring_nf;exact le_rfl

abbrev Board (I K : Type) := (I → K) × (I → I → K)

def symbols (C : Board I K) (i : I) : Symbol I K := ⟨C.1 i,.read i,C.2 i⟩

def lights (C : Board I K) : Finset I :=
  univ.filter fun i => C.1 i ≠ 0 ∨ ∃ j, C.2 i j ≠ 0

open Micro in
def Kernel.lightsCode (K : Type) [Field K] [DecidableEq K] (d : Axis I) :
    Code K (500*(d.len+1)^2) (lights (I := I) (K := K)) := by
  let q := Code.input K (Board I K × I)
  let c := q.first.last.atIdx d q.last
  let u := (c.fst I).atIdx d (Code.right K (Board I K × I) I)
  refine Code.asFunction (Code.cap (Code.mask d
    ((q.first.first.atIdx d q.last).nz.disj (Emit.any d u.nz))) ?_) ?_
  · simp only [Atom.time];ring_nf;omega
  intro x;ext;simp [lights]

variable {C : Board I K} {ρ : I → K}

theorem Base.identify (p : Base (view (symbols C) ρ) A univ) : lights C = A := by
  ext i
  simp only [lights,mem_filter,mem_univ,true_and]
  constructor
  · intro v
    by_contra k
    have z := p.special _ (mem_univ _) k
    rcases v with h|⟨j,h⟩
    · exact h z.1
    exact h (z.2 j)
  intro e
  rcases p.active _ e with h|⟨j,_,h⟩
  · exact Or.inl h
  exact Or.inr ⟨_,h⟩

end FastLDMI.Arms.Dag
