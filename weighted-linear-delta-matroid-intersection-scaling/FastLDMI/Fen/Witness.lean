import FastLDMI.Fen.Hush

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Fen
open Global.Finder Arms Polar Shoal
noncomputable section

variable {V X K : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Field K] {s : Slots V} {δ : Finset X} {ι : V → X} {π : X → V}
    {x y : V → K} {u v : X → K} {i j k p : V} {z : X} {Q : X → ℤ} {q : V → ℤ}
    {a n m l : ℕ}

open TJ
variable {d : Frame δ ι π} {q₀ : ∀ i, Q (ι i) = q i}
    {t : Finset X} {f : Fin m → X → K} {c : ℕ → ℤ}

open Wave Reef
variable {e : Stop X n} {r : Note (Fin m) K}
    {W P T : List (Entry X K n m)} {L : List X} {β : Fin m}
    {F : TF.Book X K n} {o : Entry X K n m}
    {g : Cell (Stop X n) (Fin m) K}

open Dag
variable [DecidableEq K] {C : Board (Fin m) K} {J U : Finset (Fin m)}
    {α : Fin m} {σ τ ω : Wave.State (Fin m)} {b : Stop X n → Bool}
    {A : Stop X n → Wave.Column (Fin m) K} {ρ : Fin m → K} {ξ : Stop X n → K}
    {v₀ : Stamp C J α β σ (A e) (b e) r τ a}

variable {d₀ : Base s q ι π δ L β f F W Q C J U b}
    {eq : W = P ++ (e,r) :: T}
    {u₀ : Log C J α β A b (Reef.init β U) P σ l}
    {t₀ : target π k p (e,r) = some i}


namespace Base
include d₀ eq t₀ v₀ u₀

theorem live (j : r.coeff ≠ 0) :
    ∃ x, pause δ π β f F (P ++ [(e,r)]) x ∧ x i ≠ 0 := by
  obtain ⟨u,q⟩ := open_source (v₀:=v₀) j
  obtain ⟨dn,w,_⟩ := d₀.split (eq:=eq)
  obtain ⟨t,h,_,_⟩ := d₀.located (eq:=eq) (t₀:=t₀)
  let y := fun j => if j = σ.rep α then (1:K) else 0
  have p : Cull.Allowed σ.free y := fun i k => if_neg (fun (h : i = σ.rep α) => k (h.symm ▸ u))
  obtain ⟨ρ,ξ,j₁,k,z,x⟩ := u₀.lift dn p
  let ξ' := Function.update ξ e r.coeff
  have g : Allow b ξ' := by
    intro j
    by_cases a : j = e
    · subst j;rw [t];simp [Wave.Good,d₀.shown]
    rw [show ξ' j = ξ j from Function.update_of_ne a _ _]
    exact k j
  obtain ⟨v,o,n,l⟩ := d₀.image.extend _ j₁ _ g
  have d : v (ι i) = r.coeff := by
    have k' := l _ (d₀.member (eq:=eq))
    rw [show ξ' e = r.coeff from Function.update_self ..,t] at k'
    exact (Star.dot_unit _ _).symm.trans k'
  let x' := v ∘ ι
  have f₀ : fill δ π x' = v := d₀.extend o
  have eq' : same (P.map Prod.fst) (Atoll.fresh F v) ξ := by
    intro j n
    rw [l _ (d₀.earlier (eq:=eq) j n)]
    exact Function.update_of_ne (show j ≠ e from fun a => w (a ▸ n)) _ _
  have pr : pause δ π β f F P x' := by
    unfold pause Atoll.val
    rw [f₀,n]
    exact (u₀.transfer (fun _ _ => rfl) eq').mpr z
  have t' : x' i = r.coeff := d
  refine ⟨x',(d₀.basic (eq:=eq) (t₀:=t₀) (v₀:=v₀) (u₀:=u₀) pr).mpr ?_,t'.trans_ne j⟩
  rw [t',cash,f₀,widen_at,n,x _ q,show y (σ.rep α) = 1 from if_pos rfl,mul_one]
end Base


end
end FastLDMI.Fen
