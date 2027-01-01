import FastLDMI.Cay.Site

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


def vector (ι : V → X) (π : X → V) (k p : V) (W : List (Entry X K n m))
    (β : Fin m) (f : Fin m → X → K) (F : TF.Book X K n) (D : List (Jet.Rod V K))
    (u : Cell (Stop X n) (Fin m) K) : V → K :=
  match name π k p W u with
  | .none => Atoll.rows β f F u ∘ ι
  | .some j => Resin.column D (roots ι f) j

def eval (ι : V → X) (π : X → V) (k p : V) (W : List (Entry X K n m))
    (β : Fin m) (f : Fin m → X → K) (F : TF.Book X K n) (D : List (Jet.Rod V K))
    (x : V → K) (u : Cell (Stop X n) (Fin m) K) :=
  x ⬝ᵥ vector ι π k p W β f F D u

namespace Seal
include d₁

theorem direct (u : name π k p W g = none) :
    eval ι π k p W β f F D x g = Atoll.val β f F (fill δ π x) g := by
  rw [eval,vector,u]
  exact (Frame.dot (d:=d₁.toFrame)).trans (Atoll.dot_rows ..)

theorem ordinary (u : name π k p W g = some i) :
    eval ι π k p W β f F D x g = x i + Jet.value D (cash δ π f x) i := by
  rw [eval,vector,u]
  simp only [Resin.column,dotProduct_add,Star.dot_unit,Resin.eval_effects]
  rw [show cash δ π f x = fun i => x ⬝ᵥ roots ι f i from funext (cash_eq (d:=d₁.toFrame) x)]

include wd

theorem normalized (x : V → K) :
    Same (Atoll.val β f F (fill δ π x)) (eval ι π k p W β f F D x) (Reef.all true C W Z) := by
  intro R t Y pos a
  cases v : name π k p W t with
  | none => rw [d₁.direct v]
  | some i =>
    obtain ⟨j,h⟩ := d₁.clock (pos:=pos) (mark:=v) c x
    have p := wd.response i (marked v) x (j.mpr a)
    rw [d₁.ordinary v]
    exact (h.trans (and_iff_right a)).symm.trans p

theorem paid (x : V → K) :
    Hush (Atoll.val β f F (fill δ π x)) (Reef.all true C W Z) ↔
      Hush (eval ι π k p W β f F D x) (Reef.all true C W Z) := by
  have p := d₁.normalized (wd:=wd) x
  exact (Same.hush (Z:=[]) (by rw [List.append_nil];exact p))
end Seal


end
end FastLDMI.Cay
