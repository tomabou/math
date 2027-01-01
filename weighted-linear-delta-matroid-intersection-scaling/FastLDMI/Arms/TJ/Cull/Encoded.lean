import FastLDMI.Arms.TJ.Cull.Score

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

def fire (ρ : I → K) : Script I K → List Bool
  | .empty => []
  | .say z => [decide (z.val ρ ≠ 0)]
  | .fork p q => fire ρ p ++ fire ρ q
  | .add _ p => fire ρ p
  | .lift _ _ p => fire ρ p

def tests (ρ : I → K) (l : List (Label I K)) :=
  l.map (fun v => decide (v.2.f.val ρ ≠ 0))

theorem testing (ρ : I → K) (P : Script I K) (m : List (Mark I K)) (g : I × I) :
    tests ρ (P.deck m g) = fire ρ P := by
  induction P generalizing m <;> simp_all [tests,Script.deck,fire]

theorem inactive (ρ : I → K) (P : Script I K) : true ∉ fire ρ P ↔ P.Silent ρ := by
  induction P <;> simp_all [fire,Script.Silent]

structure Encoded (M : I → Symbol I K) (A : Finset I) (φ : I → I)
    (P : Script I K) (j : I) (n : ℕ) (b : I) (l₀ : Trail I K) : Prop where
  get : (parse M A φ P j n).result = (b,l₀)
  paid : (parse M A φ P j n).time ≤ 100*P.size
  nodes : l₀.nodes ≤ P.size

def Models (P : Script I K) (x : Term I K) (j b : I) (t : Trail I K) :=
  ∀ ρ, t.run ρ (x.val ρ) (ρ j) = ⟨fire ρ P,ρ b⟩

theorem parse_tap (d : k ∉ A) (Y : Symbol I K) :
    parse M A φ (.fork (.add k (.lift A Y (.say (M k).e))) P) j n =
      let z := parse M A φ P j n
      ⟨(z.result.1,.tap k z.result.2),z.time+tapCost⟩ := by
  cases P <;> simp [parse,d]

theorem tap (d : k ∉ A) (e : Encoded M A φ P j n b l₀) (Y : Symbol I K) :
    Encoded M A φ (.fork (.add k (.lift A Y (.say (M k).e))) P) j n b (.tap k l₀) := by
  refine ⟨?_,?_,?_⟩
  · rw [parse_tap d];simp only [e.get]
  · rw [parse_tap d]
    change (parse M A φ P j n).time+20 ≤ _
    have h := e.paid
    simp only [Script.size];omega
  · have h := e.nodes
    simp only [Trail.nodes,Script.size];omega

end Cull

end
end FastLDMI.Arms.TJ
