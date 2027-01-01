import FastLDMI.Tower.Impact

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Tower
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
variable {X Y Z : List (Stash.Trace V)} {e : Stash.Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable  {G : Finset V}
variable {I : Finset V}
variable {J : Finset V} {F : V → List (Stash.Trace V)} {ρ : List (Event V K)}
variable {o' : Event V K} {ζ : Option (Event V K)}


def append (ζ : Option (Event V K)) (o : Event V K) (ρ : List (Event V K)) :=
  match ζ with
  | none => o::ρ
  | some _ => ρ

def prior : Option (Event V K) → Matrix V V K
  | none => 1
  | some e => Veil.act e

namespace Rise
variable (r₀ : Rise M a D C E x y o ζ v)
  (p₀ : Pile M a D C E x o' ρ t)
include r₀ p₀

theorem continueOn :
    Pile M a D C E y o (append ζ o' ρ) (t+v) := by
  have u := r₀.subset p₀
  obtain ⟨I,k,b⟩ := p₀.funds
  have s := k.trans u
  have h : ∀ e ∈ (o'::ρ).map snap, e.scope ⊆ o.scope :=
    fun _ g => (p₀.contains _ g).trans u
  cases z : ζ with
  | none =>
    subst ζ
    cases r₀.step with
    | fresh low add =>
      have t₀ : Reach E o.scope o.low.q (o'::ρ) := by
        rw [low]
        exact fun q m v => p₀.high _ _ fun i e => v i (u e)
      refine ⟨r₀.crown,r₀.sub,⟨I,s,?_⟩,t₀,r₀.norm _ t₀⟩
      exact push b rfl r₀.big r₀.size s r₀.funds h (fun _ m => add _ (s m))
        (fun _ m => ⟨_,_,rfl,p₀.crown.form (k m)⟩)
  | some r =>
    subst ζ
    cases r₀.step with
    | extend _ top eq low add =>
      have j := r₀.previous p₀ top eq
      subst r
      have t₀ : Reach E o.scope o.low.q ρ := by rw [← low,← eq];exact p₀.low
      refine ⟨r₀.crown,r₀.sub,⟨I,s,?_⟩,t₀,r₀.norm _ t₀⟩
      exact Tower.swap b rfl r₀.big r₀.size s r₀.funds h (fun _ m => add _ (s m))

theorem cancel :
    Ridge.action true (o'::ρ) * prior ζ = Ridge.action true (append ζ o' ρ) := by
  cases ζ with
  | none => rw [prior,mul_one];rfl
  | some z =>
    cases r₀.step with
    | extend _ top eq _ _ =>
      have j := r₀.previous p₀ top eq
      subst z
      have q := (p₀.high x.q 0 (by simp)).ok _ (List.mem_cons_self ..)
      have u : IsUnit (Veil.act o').det := fan_unit q.on
      simp only [prior,append,Ridge.action,if_true,List.map_cons,List.prod_cons,
        Matrix.mul_inv_rev,Matrix.mul_assoc,nonsing_inv_mul _ u,mul_one]

end Rise


end
end FastLDMI.Tower
