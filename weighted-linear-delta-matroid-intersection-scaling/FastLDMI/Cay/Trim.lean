import FastLDMI.Cay.Vector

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


def unmarked (π : X → V) (k p : V) (W : List (Entry X K n m)) :=
  W.filter fun z => (target π k p z).isNone

def short (π : X → V) (k p : V) (W : List (Entry X K n m)) :=
  (unmarked π k p W).filter fun z => z.2.regular

theorem split_count :
    (unmarked π k p W).length ≤ (short π k p W).length + (extras W).length := by
  induction W with
  | nil => simp [short,unmarked]
  | cons z W ih =>
    unfold short unmarked extras at *
    simp only [List.filter_filter] at ih
    cases e : (target π k p z).isNone <;> cases f : z.2.regular <;>
      simp [e,f] <;> omega

include d₀ in
theorem short_count : (short π k p W).length ≤ n+2 := by
  let E : List (Stop X n) := (List.finRange n).map inl ++ [inr (ι k),inr (ι p)]
  have r : (short π k p W).Sublist W := List.filter_sublist.trans List.filter_sublist
  have m := d₀.unique.sublist (r.map Prod.fst)
  have g : ((short π k p W).map Prod.fst).toFinset ⊆ E.toFinset := by
    intro i t
    obtain ⟨⟨e,r⟩,v,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp t)
    obtain ⟨x,j⟩ := List.mem_filter.mp v
    obtain ⟨u,h⟩ := List.mem_filter.mp x
    cases e with
    | inl => simp [E]
    | inr z =>
      have a : z ∈ L := d₀.touched u
      have b := d₀.full z (d₀.external _ a)
      have w : π z = k ∨ π z = p := by
        by_contra d
        change r.regular = true at j
        simp [target,j,address,d] at h
      rcases w with w|w <;> rw [w] at b <;> simp [E,b]
  have y := (card_le_card g).trans (List.toFinset_card_le E)
  rw [List.toFinset_card_of_nodup m,List.length_map] at y
  simpa [E] using y

include d₁ in
theorem missed : (unmarked π k p W).length ≤ m+n+2 := by
  obtain ⟨_,_,_,_,y⟩ := d₁.path
  have v := y.bound.2.2
  rw [Fintype.card_fin] at v
  have := short_count (d₀:=d₁.toBase) (k:=k) (p:=p)
  exact split_count.trans (by omega)


end
end FastLDMI.Cay
