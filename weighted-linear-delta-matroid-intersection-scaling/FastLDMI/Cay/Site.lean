import FastLDMI.Cay.Seal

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


namespace Seal
include d₁ pos mark
theorem position :
    ∃ P e r T, W = P ++ (e,r)::T ∧ record true (e,r) = [g] ∧
      target π k p (e,r) = some i ∧ R = deck true P ∧
      Y = deck true T ++ bottom true C Z := by
  obtain ⟨P,e,r,T,o,h,y⟩ := d₁.located (show g ∈ Reef.all true C W Z by rw [pos];simp) mark
  refine ⟨P,e,r,T,o,h,y,?_⟩
  exact unique_split d₁.distinct pos (by
    rw [Reef.all,o,deck,List.flatMap_append,List.flatMap_cons,h]
    simp only [List.singleton_append,List.append_assoc,List.cons_append];rfl)

theorem clock (c : ℕ → ℤ) (x : V → K) :
    let a := data s q ι π δ L β f F W c
    let h := Atoll.val β f F (fill δ π x)
    (a.past i x ↔ Hush h R) ∧ (a.done i x ↔ Hush h R ∧ h g = 0) := by
  obtain ⟨P,e',r',T,o,h,y,rfl,_⟩ := d₁.position (pos:=pos) (mark:=mark)
  obtain ⟨u,z⟩ := d₁.timing (eq:=o) (t₀:=y) c
  dsimp only
  rw [←u,←z,pause_step,h,hush_cons]
  simp [pause]

theorem before (a : Cell (Stop X n) (Fin m) K) (w : a ∈ Y) :
    n+L.idxOf (ι i) < Atoll.barrier L a := by
  obtain ⟨P,e',r',T,o,h,y,_,rfl⟩ := d₁.position (pos:=pos) (mark:=mark)
  have t := d₁.toBase.located (eq:=o) (t₀:=y)
  rcases List.mem_append.mp w with w|w
  · obtain ⟨⟨e,r⟩,m₀,x⟩ := List.mem_flatMap.mp w
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp x
    have x := (d₁.split (eq:=o)).2.2.2.2 e (List.mem_map.mpr ⟨_,m₀,rfl⟩)
    change Stop.rank L e' < Stop.rank L e at x
    rw [t.1] at x
    exact x
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp w
  exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr t.2.1) n

theorem key : g.key = some (inr (ι i)) := by
  obtain ⟨P,e,r,T,o,h,y,_⟩ := d₁.position (pos:=pos) (mark:=mark)
  have t := d₁.toBase.located (eq:=o) (t₀:=y)
  have v : g ∈ record true (e,r) := by simp [h]
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
  exact congrArg some t.1
end Seal


end
end FastLDMI.Cay
