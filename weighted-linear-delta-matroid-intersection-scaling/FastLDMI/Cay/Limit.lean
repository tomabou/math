import FastLDMI.Cay.Mass

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Cay
open Fen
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

variable {Z : Footer (Fin m) K}
variable {R Y : Page X K n m}

variable {d₁ : Seal s q ι π δ L β f F W Q C J U b Z}
    {pos : Reef.all true C W Z = R ++ g :: Y}
    {mark : name π k p W g = some i}
    {D : List (Jet.Rod V K)}
    {wd : Resin.Ready (data s q ι π δ L β f F W c) (drops π k p W) D}


include d₁
theorem bound {u : List (Fin m × Fin m)}
    (h : Group C J α β (Reef.init β U) A b W u Z) :
    mass (side π k p W (Reef.all true C W Z)) ≤ 90*(m+n+1) := by
  have h₀ : (side π k p W (Reef.all true C W Z)).Sublist
      (side π k p W (Reef.all false C W Z)) := h.sub.filter _
  refine (mass_le h₀).trans ?_
  have a : mass (bottom (E:=Stop X n) false C Z) = Work Z.all := by
    simp [bottom,mass,Work,Function.comp_def]
  have v := mass_le (show (side π k p W (bottom false C Z)).Sublist (bottom false C Z)
    from List.filter_sublist)
  obtain ⟨σ,l,w,t⟩ := h.path
  have j := filtered w (fun z => (target π k p z).isNone)
  have r := cells_le J (Reef.init β U)
  have c := (t.effort h.short).1
  rw [Fintype.card_fin] at r c
  have z := missed (d₁:=d₁) (k:=k) (p:=p)
  change work (unmarked π k p W) + _ ≤ _ + 28 * (unmarked π k p W).length at j
  rw [Reef.all,side,List.filter_append,mass_append]
  change mass (side π k p W (deck false W)) + mass (side π k p W (bottom false C Z)) ≤ _
  rw [filtered_eq (d₀:=d₁.toBase),deck_mass]
  omega


end
end FastLDMI.Cay
