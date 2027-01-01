import FastLDMI.Tower.Reach

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Tower
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
variable {X Y Z : List (Stash.Trace V)} {e : Stash.Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable  {G : Finset V}
variable {I : Finset V}
variable {J : Finset V} {F : V → List (Stash.Trace V)} {ρ : List (Event V K)}
variable {o' : Event V K} {ζ : Option (Event V K)}


def Keep (C J : Finset V) (x y : Store V K) :=
  ∀ i ∈ C, x.m i = y.m i ∧ x.q i = y.q i ∧ x.nodes (x.m i) = y.nodes (x.m i) ∧
    part C x.m (x.m i) = part J y.m (y.m i)

theorem Keep.stack (k : Keep C J x y) (u : i ∈ C) :
    Stash.stack C x i = Stash.stack J y i := by
  obtain ⟨g,_,v,d⟩ := k i u
  rw [Stash.stack,Stash.stack,d,v,g]

structure Pile (M a : ℕ) (D C E : Finset V) (x : Store V K) (o : Event V K)
    (ρ : List (Event V K)) (t : ℕ) : Prop where
  crown : Crown C x o
  sub : o.scope ⊆ E
  funds : ∃ I ⊆ o.scope, Panel M a D C I x ((o::ρ).map snap) t
  low : Reach E o.scope o.low.q ρ
  high : Reach E o.scope x.q (o::ρ)

namespace Pile
variable (d₀ : Pile M a D C E x o ρ t)
include d₀

theorem across (w : Keep C J x y) : Pile M a D J E y o ρ t := by
  have v := d₀.crown
  obtain ⟨j,r,f,s⟩ := w _ (v.sub v.hub)
  have h := v.root v.hub
  rw [h] at j f s
  rw [← j] at s
  have a : Crown J y o := by
    refine ⟨v.hub,v.group.trans s,?_⟩
    rw [← f];exact v.fork
  obtain ⟨I,g,k⟩ := d₀.funds
  refine ⟨a,d₀.sub,⟨I,g,k.across fun _ u => w.stack (v.sub (g u))⟩,d₀.low,?_⟩
  intro q u k
  exact d₀.high _ _ fun _ b => by rw [k _ b,(w _ (v.sub b)).2.1]

theorem bottom : a < 2*o.scope.card := by
  obtain ⟨I,g,k⟩ := d₀.funds
  exact k.half.trans_le (Nat.mul_le_mul_left _ (card_le_card g))

theorem contains : ∀ j ∈ (o::ρ).map snap, j.scope ⊆ o.scope := by
  obtain ⟨I,g,k⟩ := d₀.funds
  intro j h
  rcases List.mem_cons.mp h with rfl|h
  · exact Subset.rfl
  exact (List.pairwise_cons.mp k.large.2).1 _ h

theorem extra (s : a ≤ M^3) (b : 0 < a) (u : 6 ≤ n) (d : 0 < M) :
    Ridge.Stack E (o::ρ) x.q (heat ((o::ρ).map snap)) ∧
      ∀ p, heat ((o::ρ).map snap) p ≤ n + (2*t/(M^3)) := by
  obtain ⟨I,g,k⟩ := d₀.funds
  refine ⟨by simpa using d₀.high x.q 0 (by simp),?_⟩
  intro p
  have := Nat.le_div_iff_mul_le (pow_pos d 3) |>.mpr
    (by rw [mul_comm]; exact k.enough s b p :
      (heat ((o::ρ).map snap) p - 6)*M^3 ≤ 2*t)
  omega
end Pile


end
end FastLDMI.Tower
