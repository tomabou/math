import FastLDMI.Ibis.Guide

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Ibis
open Global.Finder Arms Polar Reef Crag
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
variable {ρ : U → ℤ} {m : Heavy.Machine U K} {γ : ℕ}


structure Rates (k : U) (Z : List (Ink U V K)) (J : List U)
    (tag : Ink U V K → U) (q : U → ℤ) (a : ℤ) (ρ : U → ℤ) : Prop where
  pivot : ρ k = a
  outside : ∀ i, i ∉ J → ρ i = q i
  color : ∀ e ∈ special Z, Fen.colored q (ρ (tag e)) e.vec

structure Values (k p : U) (f : U → K) (L : Ledger U V K)
    (tag : Ink U V K → U) (x : U → K) (v : Heavy.Signal U K) : Prop where
  pivot : v.1 k = x p / f p
  extra : ∀ e ∈ special L.entries, v.1 (tag e) = act x e
  source : ∀ z ∈ L.rods, v.2 z.key = L.cash x z.key

structure Published (k p h : U) (S : Slots U) (f : U → K) (q : U → ℤ) (a : ℤ)
    (L : Ledger U V K) (tag : Ink U V K → U) (pick : Ink U V K → Finset U)
    (m : Heavy.Machine U K) (γ : ℕ) : Prop where
  wide : 4 ≤ γ
  width : m.special.length ≤ γ * Heavy.side S h
  rate : Rates k L.entries m.special tag q a m.price
  height : m.height = Ibis.height (L.entries.map tag)
  bands : m.bands = Jet.publish S h q a 0 L.rods
  lookup : ∀ e ∈ L.entries, (m.lookup (tag e)).Ensures (· = pick e)
    (γ * Fintype.card U * Heavy.side S h)
  up : ∀ x, (m.up x).Ensures (Values k p f L tag x) (γ * Heavy.side S h)

include τ in
theorem guest (v : e ∈ L.entries) : tag e ∈ J ↔ e ∈ special L.entries := by
  constructor
  · intro b
    rw [Crag.special,List.mem_filter]
    refine ⟨v,?_⟩
    cases u : e.name with
    | none => rfl
    | some i =>
      rw [τ.preserve _ v _ u] at b
      exact ((τ.outside _).mpr ⟨e,v,u⟩ b).elim
  intro s
  by_contra a
  obtain ⟨x,h,q',r⟩ := Labels.ordinary (b:=τ) a
  have eq := Labels.inject (b:=τ) h v r
  subst x
  simp [Crag.special,q'] at s

include τ g₀ in
theorem rates (u : Rates k L.entries J tag q a ρ) (m : e ∈ L.entries) :
    Fen.colored q (ρ (tag e)) e.vec := by
  by_cases b : tag e ∈ J
  · exact u.color _ ((guest (τ:=τ) m).mp b)
  obtain ⟨t,r,z⟩ := g₀.hue _ m
  obtain ⟨x,h',v,y⟩ := Labels.ordinary (b:=τ) b
  have e' := Labels.inject (b:=τ) h' m y
  subst x;rw [u.outside _ b,z _ v]
  exact r

include τ g₀ w in
theorem exact_rows (u : Rates k L.entries J tag q a ρ) :
    Heavy.Exact k S B f q a (record k L.entries tag pick) ρ := by
  refine ⟨correct (w:=w) (g₀:=g₀) (τ:=τ),rfl,Labels.rank_inj (b:=τ),u.pivot,?_⟩
  intro i n
  obtain ⟨e,b,rfl⟩ := Labels.row (b:=τ) n
  rw [Labels.vec (b:=τ) b]
  exact rates (τ:=τ) (g₀:=g₀) u b

end
end FastLDMI.Ibis
