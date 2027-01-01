import FastLDMI.Arms.Dag.ExecSeries

/-! # End-to-end preparation bound and mathematical output contract -/
open Finset LDMI
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {A : Finset I} {o : Order I} {n : ℕ} {C : Board I K}
    {T : List (I × I)} {S : List (Script I K)}

omit [DecidableEq K] [Fintype I] in
theorem Base.change {M : I → Symbol I K} {ρ η : I → K} {L : Finset I}
    (a : Base (view M ρ) A L) : Base (view M η) A L :=
  ⟨a.upper,a.sub,a.active,a.special⟩

/-- Catalog of tests. The permanent column table can be represented
by the two input arrays and a read node per position. The six actions
per position are three reads (including the index), two writes for
the read node and one installation. The order axis charges its own
creation when it is built by a caller. -/
inductive Prepare (o : Order I) (C : Board I K) (T : List (I × I)) :
    List (Script I K) → ℕ → Prop
  | build {J ψ S n} :
      ExecSeries o (symbols C) (lights C) univ id T J ψ S n →
      Prepare o C T S ((Kernel.lightsCode K o.axis).time C +
        6*o.axis.len + charge (K := K) o [.initial,.enter,.done] + n)

structure Catalog (C : Board I K) (T : List (I × I)) (S : List (Script I K)) : Prop where
  correct : ∀ ρ, Running (symbols C) ρ univ T S
  count : entries S < Fintype.card I
  size : nodes S ≤ 16*Fintype.card I + 12*T.length

theorem prepare_terminates (b : Base (view (symbols C) 0) A univ)
    (o : Order I) (T : List (I × I)) : ∃ S n, Prepare o C T S n := by
  have h : lights C = A := b.identify
  subst A
  obtain ⟨_,_,_,v⟩ := Series.terminates b.initial (.refl _ _) T
  obtain ⟨_,r⟩ := v.run o
  exact ⟨_,_,.build r⟩

def volume (I : Type) [Fintype I] (T : List (I × I)) := Fintype.card I + T.length + 1

theorem Prepare.valid (v : Prepare o C T S n) (b : Base (view (symbols C) 0) A univ)
    (e : A.Nonempty) :
    Catalog C T S ∧ n ≤ 6000000 * (Fintype.card I+1) * volume I T := by
  have h : lights C = A := b.identify
  subst A
  cases v with
  | build q =>
    obtain ⟨m,k⟩ := q.read.first b e (fun _ => rfl)
    refine ⟨⟨fun ρ => q.read.correct b.change.initial (.refl _ _),m,k⟩,?_⟩
    have u := (Kernel.lightsCode K o.axis).bounded C
    have y := charge_le (K := K) o [.initial,.enter,.done] (by simp)
    have l := q.bound
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right u _) y) l).trans ?_
    have c : 2*nodes S + T.length+1 ≤ 32 * volume I T := by unfold volume;omega
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ c) _).trans ?_
    simp only [fee,rate,Axis.length_eq,volume]
    ring_nf;omega

end FastLDMI.Arms.Dag
