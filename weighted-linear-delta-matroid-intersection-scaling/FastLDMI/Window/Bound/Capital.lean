import FastLDMI.Window.Bound.Balance

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Bound
open Cost
variable {X : Sheet V K} {E₁ : Data V K} {z₁ : Trace V} {w₁ : V → Record V} {q₁ : V → ℤ}

variable (a₀ : Before C z E D g w) (x₀ : Checkpoint C z E M q c p κ s t y w g keep X)
  (a₁ : After D t X g m q E₁ z₁ w₁ q₁)

def roots (E : Data V K) := ((univ : Finset V).image E.hub).card

def growth (E D : Data V K) := roots D - roots E

def tickets (E : Data V K) (z : Trace V) :=
  let n := Fintype.card V
  9*(n-(live z).card) + 11*(n-(solid E z).card) + 2*roots E

def reserve (E : Data V K) (z : Trace V) (w : V → Record V) (q : V → ℤ) :=
  balance E z w q + (Fintype.card V+1)*tickets E z

def work (C : Clerk V K) (z : Trace V) (E D : Data V K) (s t : State V K) :=
  1+(Relay.added t).card+mergers D t+(fresh C z E s t).card+(displaced C z E s).card

def reopens (E D : Data V K) (C : Clerk V K) (z : Trace V) (keep : V → Bool) :=
  1+spent C z+(light D keep).card+growth E D

theorem reserve_le (E : Data V K) (z : Trace V) (w : V → Record V) (q : V → ℤ) :
    reserve E z w q ≤ 23*(Fintype.card V+1)^2 := by
  have h : tickets E z ≤ 22*Fintype.card V := by
    have h : roots E ≤ Fintype.card V := card_le_univ _
    simp only [tickets]
    omega
  exact (Nat.add_le_add (balance_le E z w q) (Nat.mul_le_mul_left _ h)).trans (by
    ring_nf;omega)

include a₁ x₀

theorem roots_eq : roots E₁ = t.groups.card := by
  have k : t.groups.image E₁.hub = univ.image E₁.hub := by
    apply subset_antisymm (image_mono _ (subset_univ _))
    intro j m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨t.tag i,mem_image_of_mem _ (mem_univ _),
      (a₁.group _ _).mpr (x₀.context.valid.shape.fix _)⟩
  rw [roots,← k]
  apply card_image_of_injOn
  rintro i x j y h
  obtain ⟨i,_,rfl⟩ := mem_image.mp x
  obtain ⟨j,_,rfl⟩ := mem_image.mp y
  simpa only [x₀.context.valid.shape.fix] using (a₁.group _ _).mp h

theorem reduction : mergers D t + roots E₁ ≤ growth E D + roots E := by
  have p := x₀.init.then_go x₀.final
  have h : t.groups.card ≤ roots D := reduced (initial_valid x₀.context.valid.facts) p
  change roots D-t.groups.card+_ ≤ roots D-roots E+roots E
  rw [roots_eq x₀ a₁]
  omega

end Bound

end
end FastLDMI.Gliding
