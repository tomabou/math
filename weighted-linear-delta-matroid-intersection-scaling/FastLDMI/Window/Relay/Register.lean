import FastLDMI.Window.Relay.Post

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Relay
variable {b : V → Bool} {v : Index V} {r₀ : Option V → ℕ}
variable {J : Dates V} {e₁ : Bank V K}

def register (v : Index V) (d : Desk V K) (r : V → V) (g : V → ℕ)
    (m : ℕ) (J : Dates V) (e : Bank V K) (w : V → Record V) :=
  let Q := Agenda.empty v r
  let a := v.fill (reset V) (post d r Q.value g m J e w)
  (⟨a.value,Q.cost+a.cost+steps [.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.jump,.read,.write]⟩ : Result (V → Record V))

theorem Right.register_ok (u : Right s g m J) (v : Index V) (a : e.Serves E κ)
    (b : Function.Injective g) (t : d.Plays D s R p) (w : V → Record V) :
    let k := register v d D.hub g m J e w
    (∀ h, Saved D E s g m w h (k.value h)) ∧
    k.cost ≤ 75+(221+(65+κ)*(added s).card)*Fintype.card V := by
  obtain ⟨f,l⟩ := Agenda.empty_ok v D.hub
  have z (h : V) := u.post_ok h a b t f w
  let c := 64+(65+κ)*(added s).card
  have r : (∑ h, (100+c*(family D.hub h).card)) = 100*Fintype.card V+c*Fintype.card V := by
    have y := Finset.sum_fiberwise univ D.hub (fun _ => (1:ℕ))
    simp only [family,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
      mul_one,← Finset.mul_sum] at y ⊢
    rw [y,mul_comm _ 100]
  obtain ⟨x,y⟩ := fill_variable v (reset V) (c := fun h => 100+c*(family D.hub h).card)
    (fun i => (z i).2)
  rw [← Index.list_sum _ v.nodup,v.complete,r,v.length] at y
  rw [v.length] at l
  simp only [register,x,steps,List.length_nil,List.length_cons]
  refine ⟨fun h => (z h).1,?_⟩
  unfold c at y
  rw [add_mul 64] at y
  rw [add_mul 221]
  omega

end Relay

end
end FastLDMI.Gliding
