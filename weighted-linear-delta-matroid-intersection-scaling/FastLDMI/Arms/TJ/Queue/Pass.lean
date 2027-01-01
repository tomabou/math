import FastLDMI.Arms.TJ.Queue.Prime

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Queue

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s t u v w D : Finset V} {g f x y r : V → K} {j k : V}
    {P M L R : List (Site V K)} {X Y : Site V K}
    {C : V → V → K} {l : List V}

open Portal


variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K}
    {z : I → Finset V} {P L R : List (Band I V K)} {X Y : Band I V K}
    {a b : Finset I} {i p : I} {J : V → Board I K} {T : List (I × I)}

variable {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : I → I → K} {S : Finset (Lane.Idx A I)} {a₀ b₀ : A}
    {p₀ : Lane.Idx A I × Lane.Idx A I}
open Lane Crowd Group

variable {W : List (Label (Idx A I) K)} {Y : Label (Idx A I) K}
    {U : Finset (Idx A I)} {φ : Idx A I → Idx A I} {n : ℕ}
    {ρ : I → K} {o : Order (Idx A I)} {omitAt : ℕ → Bool}

variable {F : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

variable [DecidableEq K]
    {W' : List (Label (Idx A I) K)} {b' : ℕ → Bool}
    {F : List (Script (Idx A I) K)} {c q : ℕ}

inductive Generate (o : Order (Idx A I)) (π : A → V) (J : V → Board I K) (H : I → I → K)
    (a₀ : A) (T : List (I × I)) (a : Finset I) :
    List (Label (Idx A I) K) → (ℕ → Bool) → ℕ → Prop
  | run {U φ F W u x y} :
      ExecSeries o (symbols (feed π J H)) (flash o π J H).result univ
        (unify a₀) (Lane.tags A T) U φ F x →
      Shield.Post o (feed π J H) (flash o π J H).result (unify a₀)
        (Lane.push A a) (Lane.tags A T) F W u y →
      Generate o π J H a₀ T a W u (startup o T + (flash o π J H).time + x + y)

theorem Generate.same (p : Generate o π J H a₀ T a W omitAt n)
    (q : Generate o π J H a₀ T a W' b' c) : W = W' ∧ omitAt = b' ∧ n = c := by
  cases p with | run p g =>
    cases q with | run q k =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := p.same q (subset_univ _)
      obtain ⟨rfl,rfl,rfl⟩ := g.same k
      exact ⟨rfl,rfl,rfl⟩

theorem generate (p : Program h B s l C v z L J T π H)
    (e : ∀ b, a₀ ≤ b) (o : Order (Idx A I)) (a : Finset I) :
    ∃ W u n, Generate o π J H a₀ T a W u n := by
  have w := p.paint e 0
  rw [wide_zero,← flash_eq (o:=o)] at w
  obtain ⟨_,_,_,x⟩ := Series.terminates w (.refl _ _) (Lane.tags A T)
  obtain ⟨_,r⟩ := x.run o
  obtain ⟨_,_,_,y⟩ := Shield.post_exists w x o (Lane.push A a)
  exact ⟨_,_,_,.run r y⟩

end Queue

end
end FastLDMI.Arms.TJ
