import FastLDMI.Tower.Mark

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


theorem suits_more (g : e.scope = G) (b : M < G.card) (u : G.card ≤ a)
    (z : Suits M a X) (w : ∀ j ∈ X, j.scope ⊆ G) :
    Suits M a (e::X) := by
  constructor
  · intro j p
    rcases List.mem_cons.mp p with rfl|p
    · rw [g]
      exact ⟨b,u⟩
    exact z.1 _ p
  rw [List.pairwise_cons,g]
  exact ⟨w,z.2⟩

theorem launch (h : a < 2*G.card) (g : e.scope = G) (b : M < G.card) (u : G.card ≤ a)
    (w : Affords M a D C G x y t)
    (j : ∀ i ∈ G, stack C y i = e :: F i)
    (k : ∀ i ∈ G, coin M D C x i ≤ debt D M (F i)) :
    Panel M a D C G y [e] t := by
  refine ⟨h,suits_more g b u (by simp [Suits]) (by simp),F,
    fun _ r => by rw [j _ r];rfl,?_⟩
  rw [silence,silence,add_zero,g]
  exact (w G (Subset.refl _)).trans (Nat.add_le_add (sum_le_sum k) le_rfl)

theorem push (p : Panel M a D C I x X t)
    (e₀ : e.scope = G) (b : M < G.card) (u : G.card ≤ a)
    (g : I ⊆ G) (w : Affords M a D C G x y v) (o : ∀ j ∈ X, j.scope ⊆ G)
    (j : ∀ i ∈ I, stack C y i = e :: stack C x i)
    (k : ∀ i ∈ I, ∃ q r, X = q::r ∧ stack C x i = q::(stack C x i).tail) :
    Panel M a D C I y (e::X) (t+v) := by
  apply p.next g w (suits_more e₀ b u p.large o)
  · rw [silence,e₀,add_comm]
  intro i h f d
  obtain ⟨q,r,u₀,b₀⟩ := k i h
  rw [j i h,List.tail_cons,List.tail_cons,u₀]
  rw [u₀,List.tail_cons] at d
  exact b₀.trans (congrArg _ d)

theorem swap (p : Panel M a D C I x X t)
    (e₀ : e.scope = G) (b : M < G.card) (u : G.card ≤ a)
    (g : I ⊆ G) (w : Affords M a D C G x y v) (o : ∀ j ∈ X, j.scope ⊆ G)
    (j : ∀ i ∈ I, (stack C y i).tail = (stack C x i).tail) :
    Panel M a D C I y (e::X.tail) (t+v) := by
  refine p.next g w (suits_more e₀ b u p.large.tail (fun _ a => o _ (List.mem_of_mem_tail a)))
    ?_ (by intro i h _ g; rw [j i h];exact g)
  rw [silence,e₀,add_comm]
  exact Nat.add_le_add (tail_count ..) le_rfl


end
end FastLDMI.Tower
