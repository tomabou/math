import FastLDMI.Cay.Tag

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
abbrev Page (X K : Type) (n m : ℕ) := List (Cell (Stop X n) (Fin m) K)
variable {R Y : Page X K n m}


structure Seal (s : Slots V) (q : V → ℤ) (ι : V → X) (π : X → V)
    (δ : Finset X) (L : List X) (β : Fin m) (f : Fin m → X → K)
    (F : TF.Book X K n) (W : List (Entry X K n m)) (Q : X → ℤ)
    (C : Board (Fin m) K) (J U : Finset (Fin m))
    (b : Stop X n → Bool) (Z : Footer (Fin m) K) : Prop extends
    Base s q ι π δ L β f F W Q C J U b where
  path : ∃ α A τ l, Log C J α β A b (Reef.init β U) W τ l
  distinct : (Reef.all true C W Z).Nodup

variable {d₁ : Seal s q ι π δ L β f F W Q C J U b Z}
namespace Seal
include d₁
theorem lone (v : (e,r) ∈ W) (y : target π k p (e,r) = some i) :
    ∃ t, record true (e,r) = [t] := by
  obtain ⟨α,A,τ,l,h⟩ := d₁.path
  obtain ⟨_,_,_,b,_⟩ := h.member _ _ v
  obtain ⟨e',_,j,_⟩ := d₁.real v y
  exact single (v₀:=b) (by rw [e'];exact d₁.shown _) j

theorem located (j : g ∈ Reef.all true C W Z) (v : name π k p W g = some i) :
    ∃ P e r T, W = P ++ (e,r) :: T ∧ record true (e,r) = [g] ∧
      target π k p (e,r) = some i := by
  rcases List.mem_append.mp j with t|t
  · obtain ⟨⟨e,r⟩,y,h⟩ := List.mem_flatMap.mp t
    have u : g.key = some e := by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h;rfl
    rw [name,u,at_event (d₀:=d₁.toBase) y] at v
    obtain ⟨s,l⟩ := d₁.lone y v
    rw [l,List.mem_singleton] at h
    obtain ⟨P,T,o⟩ := List.mem_iff_append.mp y
    exact ⟨_,_,_,_,o,by rw [l,h],v⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
  contradiction

theorem named (v : Resin.Has (drops π k p W) i) :
    ∃ g ∈ Reef.all true C W Z, name π k p W g = some i := by
  obtain ⟨⟨e,r⟩,y,t⟩ := dropped.mp v
  obtain ⟨g,k'⟩ := d₁.lone y t
  have s : g ∈ record true (e,r) := by rw [k'];simp
  refine ⟨_,List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,y,s⟩),?_⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp s
  exact (at_event (d₀:=d₁.toBase) y).trans t
end Seal


end
end FastLDMI.Cay
