import FastLDMI.Drift.Light

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}


structure First (p : Profile) (m : ℕ) : Prop where
  hit : p m
  least : ∀ ⦃n⦄, p n → m ≤ n

theorem first {p : Profile} (w : ∃ j, p j) : ∃ m, First p m := by
  classical
  exact ⟨Nat.find w,Nat.find_spec w,fun _ y => Nat.find_min' w y⟩

def quiet (s : Slots V) (B : Matrix V V K) (f : V → K) (i : V) (g : V → K) :=
  ∀ n, ¬used s B f g i n

structure Seed (s : Slots V) (B : Matrix V V K) (h : V) (f : V → K) (i : V)
    (g : V → K) : Prop where
  member : s.hub i = h
  silent : quiet s B f i g
  awake : g i ≠ 0

variable {R b c : ℕ} {z₁ : First (F s B h f) R}
include w z₁

theorem bounded (m : s.hub i = h) (v : quiet s B f i g)
    (z : P s B h f i b) (y : G s B h g c) :
    R ≤ b+c ∧ (b+c = R → g i ≠ 0) := by
  obtain ⟨r,j,l₁,x,y⟩ := ((law (w:=w) m g (b+c)).right
    ⟨b,c,le_rfl,z,y⟩).resolve_left (v _)
  have := z₁.least x
  refine ⟨by omega,fun t => ?_⟩
  rw [show j = 0 by omega] at y
  exact (Q_zero (w:=w) _ _).mp y

theorem orders (d : Seed s B h f i g) :
    ∃ b c, First (P s B h f i) b ∧ First (G s B h g) c ∧ b+c = R := by
  obtain ⟨b,c,t,x,y⟩ := ((law (w:=w) d.member g R).mid
    ⟨R,0,le_rfl,z₁.hit,(Q_zero (w:=w) _ _).mpr d.awake⟩).resolve_right (d.silent _)
  have w₁ {b c} (u : P s B h f i b) (v : G s B h g c) :=
    (bounded (z₁:=z₁) (w:=w) d.member d.silent u v).1
  have := w₁ x y
  exact ⟨b,c,⟨x,fun j u => by have := w₁ u y;omega⟩,
    ⟨y,fun j u => by have := w₁ x u;omega⟩,by omega⟩


end
end FastLDMI.Drift
