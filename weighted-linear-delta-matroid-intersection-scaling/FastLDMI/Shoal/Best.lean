import FastLDMI.Shoal.Increase

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

open Dag Stop
variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {d₀ : I → Finset V}
    {M L₀ N₀ : List (Band I V K)} {e e' : Stop V n} {a a' w : Finset I}
    {C : Board I K} {X₀ : Band I V K} {i₀ j₁ : I}

namespace Panel
variable (u₀ : Panel h q B A p H l r M t m F j₀ v d₀)
include u₀


theorem best (k : ok l e) (w : Passes B A p M F v g e a)
    (p₀ : ∀ b, Passes B A p M F v g e b → Beats a b)
    (y : ∀ e' : Stop V n, ok l e' → rank l e' < rank l e →
      ∀ b, ¬Passes B A p M F v g e' b) :
    Best H l h B A g (read p F j₀ d₀ e a) := by
  have win (d : Stop V n) (m : ok l d) (v₁ : rank l d ≤ rank l e)
      (b : Finset I) (t₁ : Passes B A p M F v g d b) : e = d ∧ Beats a b := by
    have e₁ := Stop.inj m (eq_of_le_of_not_lt v₁ (fun f => y d m f b t₁))
    subst d;exact ⟨rfl,p₀ b t₁⟩
  obtain ⟨e₁,m₁,g₁,b,E,u,w₁,v₁⟩ := u₀.realize k w
  obtain ⟨e₂,m₂,g₂,c,v₂,w₂,_⟩ := u₀.improve m₁ u (More.refl _ _ _) v₁
  obtain ⟨eq,u₂⟩ := win e₂ m₂ (g₂.trans g₁) c v₂
  have j := Stop.inj m₁ (le_antisymm g₁ ((le_of_eq (congrArg _ eq)).trans g₂))
  have b' := (cycle w₁ u₂ w₂).1
  subst e₁ b
  refine ⟨v₁,fun s y n => ?_⟩
  obtain ⟨e',m',g',c,v',w',r⟩ := u₀.improve k u y n
  obtain ⟨e₃,u₃⟩ := win e' m' g' c v'
  exact r e₃ (against u₃ w')

end Panel


end
end FastLDMI.Shoal
