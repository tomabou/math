import FastLDMI.Fen.Basis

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
include d₀ eq

theorem member : Stop.ok L e := d₀.touched (r:=r) (by rw [eq];simp)

theorem earlier :
    ∀ y ∈ P.map Prod.fst, Stop.ok L y := by
  intro y n
  apply Atoll.mem_line.mp
  rw [←d₀.index,eq,List.map_append]
  exact List.mem_append_left _ n

include t₀

theorem located : e = inr (ι i) ∧ ι i ∈ L ∧ r.regular ∧ i ≠ k ∧ i ≠ p :=
  d₀.real (by rw [eq];simp) t₀

theorem rank : n+L.idxOf (ι i) = P.length := by
  have x := (d₀.split (eq:=eq)).2.2.2.1
  change Stop.rank L e = P.length at x
  rw [(d₀.located (eq:=eq) (t₀:=t₀)).1] at x
  exact x

theorem timing (c : ℕ → ℤ) :
    pause δ π β f F P = (data s q ι π δ L β f F W c).past i ∧
    pause δ π β f F (P ++ [(e,r)]) = (data s q ι π δ L β f F W c).done i := by
  simp only [data,rank (d₀:=d₀) (eq:=eq) (t₀:=t₀),eq,List.take_length_add_append]
  rw [List.take_append_of_le_length le_rfl,List.take_length]
  simp

theorem before (j : V) (y : Resin.Has (drops π k p T) j) :
    s.height j < s.height i := by
  obtain ⟨⟨e',r'⟩,u,t⟩ := dropped.mp y
  have q := d₀.real (show (e',r') ∈ W from by rw [eq];simp [u]) t
  have o := d₀.located (eq:=eq) (t₀:=t₀)
  have z := (d₀.split (eq:=eq)).2.2.2.2 _ (List.mem_map_of_mem (f:=Prod.fst) u)
  change Stop.rank L e < Stop.rank L e' at z
  rw [o.1,q.1] at z
  have r := d₀.ordered _ o.2.1 _ q.2.1 (Nat.lt_of_add_lt_add_left z)
  rwa [d₀.back,d₀.back] at r
end Base


end
end FastLDMI.Fen
