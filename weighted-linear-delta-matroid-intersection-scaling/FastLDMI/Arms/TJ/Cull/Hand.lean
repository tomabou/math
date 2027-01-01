import FastLDMI.Arms.TJ.Cull.Engage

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

variable {tag : I × I} {z : Option I} {r₀ : Trail.Flags K}
namespace Pay

def hand (o : Order I) (C : Board I K) (A L : Finset I) (φ : I → I) (J : Finset I)
    (ψ : I → I) (U : Finset I) (tag : I × I) (P : Script I K) : Measured (Reply I K) :=
  let y := match P with
    | .lift _ _ (.lift _ _ p) => engage o (symbols C) A L φ J ψ U tag P p
    | .lift _ _ (.say (.read k)) => solo o A J ψ U k P tag
    | _ => table o (idle A J ψ U) []
  ⟨y.result,y.time+steps [
    .read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.read,
    .read,.jump,.read,.read,.read,.jump]⟩

theorem hand_spec (o : Order I) (p : Paint (view (symbols C) 0) A L φ)
    (w : Probe (symbols C) A L φ i j J ψ P) (U : Finset I) :
    let z := hand o C A L φ J ψ U (i,j) P
    Result A L φ J ψ U (P.deck [] (i,j)) z.result ∧
      z.time ≤ 254*P.size+56*Fintype.card I+81 := by
  cases w with
  | gone | same | none =>
    obtain ⟨e,h⟩ := idle_spec (K:=K) o A L φ U []
    dsimp only [hand]
    rw [e]
    refine ⟨base p _,?_⟩
    change _+16 ≤ _
    omega
  | left x y _ =>
    obtain ⟨e,h⟩ := solo_spec o A (L.erase i) φ U i
      (.lift A (symbols C j) (.say (symbols C i).e)) (i,j)
    dsimp only [hand,symbols] at e h ⊢
    rw [e]
    refine ⟨?_,?_⟩
    · dsimp only [Script.deck]
      exact single p x y rfl _
    change _+16 ≤ _
    omega
  | right x y _ =>
    obtain ⟨e,h⟩ := solo_spec o A (L.erase j) φ U j
      (.lift A (symbols C i) (.say (symbols C j).e)) (i,j)
    dsimp only [hand,symbols] at e h ⊢
    rw [e]
    refine ⟨?_,?_⟩
    · dsimp only [Script.deck]
      exact single p x y rfl _
    change _+16 ≤ _
    omega
  | merge x y z e f =>
    obtain ⟨r,h⟩ := engage_spec o (fun _ => rfl) p x y z e f U
    dsimp only [hand,restoreBoth] at r h ⊢
    exact ⟨r,Nat.add_le_add_right h 16⟩

end Pay

end Cull

end
end FastLDMI.Arms.TJ
