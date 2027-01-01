import FastLDMI.Cay.Trim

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


theorem filtered (w : Log C J α β A b σ W τ l) (z : Entry X K n m → Bool) :
    work (W.filter z) + 16 * (cells J τ).card ≤
      16 * (cells J σ).card + 28 * (W.filter z).length := by
  induction w with
  | nil => simp [work]
  | @cons σ e r σ' a P τ c h w ih =>
    rw [List.filter_cons]
    obtain ⟨x,y,_⟩ := h.budget
    split
    · rw [List.length_cons]
      change Work r.raw + work (P.filter z) + _ ≤ _
      omega
    have g : (cells J σ').card ≤ (cells J σ).card := by
      cases h with
      | made u => exact card_le_card u.subset
    omega


def side (π : X → V) (k p : V) (W : List (Entry X K n m)) (Y : Page X K n m) :=
  Y.filter fun u => (name π k p W u).isNone

include d₀ in
theorem filtered_eq : side π k p W (deck false W) = deck false (unmarked π k p W) := by
  unfold side deck unmarked
  rw [List.filter_flatMap]
  suffices ∀ P : List (Entry X K n m), P.Sublist W →
      P.flatMap (fun z => (record false z).filter fun y => (name π k p W y).isNone) =
        (P.filter fun z => (target π k p z).isNone).flatMap (record false) from this W (.refl _)
  intro P t
  induction P with
  | nil => rfl
  | cons z P ih =>
    rcases z with ⟨e,r⟩
    have u := at_event (d₀:=d₀) (k:=k) (p:=p) (t.subset (List.mem_cons_self ..))
    rw [List.flatMap_cons,List.filter_cons,ih ((List.sublist_cons_self ..).trans t)]
    simp only [record,List.filter_map,Function.comp_def,name,u]
    cases h : (target π k p (e,r)).isNone <;> simp [record]


end
end FastLDMI.Cay
