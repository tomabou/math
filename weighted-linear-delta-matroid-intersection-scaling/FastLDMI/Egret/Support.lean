import FastLDMI.Egret.Basket

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Egret
open Global.Finder Arms Polar Reef Crag Ibis
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
    {ρ : U → ℤ} {m : Heavy.Machine U K} {γ n c N : ℕ} {w₀ : Axis U}
    {T : Folio U V K} {Y : List (Stub U V)}
variable {D : List U} {v : Pool k Z A} {o : List.Forall₂ (Match n) Z Y}
open Pulse


def recover (w₀ : Axis U) (unpack : Finset V → Pulse (Finset U))
    (r : U → Option (Pull V)) (i : U) := do
  let t ← Pulse.read r i
  Pulse.cases t (fun _ => mask w₀ (fun _ => ref false)) (fun p => do
    let y ← p ()
    unpack y)

include b o
theorem recover_ok (w₀ : Axis U) (unpack : Finset V → Pulse (Finset U))
    (r : ∀ e ∈ Z, (unpack e.pick).Ensures (· = pick e) c) (m : e ∈ Z) :
    (recover w₀ unpack (basket w₀ (Z.map tag) Y).val (tag e)).Ensures
      (· = pick e) (8+n+c) := by
  obtain ⟨t,a,h⟩ := get (b:=b) (o:=o) w₀ m
  obtain ⟨v,z⟩ := h
  obtain ⟨eq,x⟩ := r _ m
  simp only [recover,Ensures,bind_val,bind_time,Pulse.read,a,Pulse.cases,v,eq,true_and]
  omega

end
end FastLDMI.Egret
