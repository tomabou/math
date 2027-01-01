import FastLDMI.Egret.Values

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Falcon
open Global.Finder Arms Polar Reef Crag Ibis Egret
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
open Pulse
variable {C : Context U V K} {X : Site V K}
    {β b₀ n₀ : ℕ} {D : Axis V} {j₀ : Carries C X L T c N b₀ n₀}
    {unpack : Finset V → Pulse (Finset U)}


def finish (w₀ : Axis U) (D : Axis V) (k p : U) (S : Slots U) (f : U → K)
    (h : U) (q : U → ℤ) (a : ℤ) (C : Context U V K) (T : Folio U V K)
    (unpack : Finset V → Pulse (Finset U)) (A R : List U) := do
  let J ← Pulse.cons k A
  let z ← tab D (fun _ => ref (0:K))
  let send ← ref (dispatch C T J z)
  let ρ ← paint w₀ send q k a A J
  let y ← ranks w₀ R
  let D ← Jet.issue S h q a 0 T.rods
  let B ← basket w₀ R T.items
  let lookup ← ref (recover w₀ unpack B)
  let up ← ref (evaluate send k p f A)
  ref (Heavy.Machine.mk ρ y J D lookup up)

def produce (w₀ : Axis U) (D : Axis V) (k p : U) (S : Slots U) (f : U → K)
    (h : U) (q : U → ℤ) (a : ℤ) (C : Context U V K) (T : Folio U V K)
    (unpack : Finset V → Pulse (Finset U)) := do
  let Y ← ref T.items
  let A ← missing w₀ k Y
  let R ← assign k Y A
  finish w₀ D k p S f h q a C T unpack A R

structure Budget (W d s β c N b₀ : ℕ) : Prop where
  side : 1 ≤ s
  cover : s ≤ W
  fee : 1 ≤ β
  amount : c*b₀+1 ≤ β*s
  axes : d ≤ N
  rank : N ≤ 4*W

structure Ready (w₀ : Axis U) (D : Axis V) (C : Context U V K) (T : Folio U V K)
    (S : Slots U) (h : U) (L : Ledger U V K)
    (unpack : Finset V → Pulse (Finset U)) (pick : Ink U V K → Finset U)
    (β c N b₀ : ℕ) : Prop where
  frame : Fen.Frame C.dummy C.embed C.project
  room : Budget w₀.len D.len (Heavy.side S h) β c N b₀
  read : ∀ e ∈ L.entries, (unpack e.pick).Ensures (· = pick e)
    (100 * w₀.len * Heavy.side S h)

def fee (β : ℕ) := 20000*β

end
end FastLDMI.Falcon
