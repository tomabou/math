import FastLDMI.Window.Bound.Inherit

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

def bit (p : Prop) := by
  classical
  exact if p then (1:ℕ) else 0

omit [DecidableEq K] [Field K] [Fintype V] [DecidableEq V] in
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> omega

private theorem combine {A B C D : Prop} {u : ℕ}
    (test : u = 0 →
      (A → D) ∧ (B → D) ∧ (C → D) ∧ (A → B → False) ∧ (A → C → False) ∧ (B → C → False)) :
    bit A + bit B + bit C ≤ bit D + 3*u := by
  by_cases h : u = 0
  · have x := test h
    classical
    simp only [bit]
    split_ifs <;> grind
  have a := bit_le A
  have b := bit_le B
  have c := bit_le C
  omega

include x₀

theorem recent (n : i ∉ fresh C z E s t) (k : 0 < t.stamp i) :
    i ∈ fixed C z E s := by
  by_contra h
  exact n (mem_sdiff.mpr ⟨key.mpr k,h⟩)

include a₀ a₁

theorem pair (o : Main E) (i j : V) :
    bit (Credit E₁ z₁ w₁ q₁ i j) + bit ((i,j) ∈ pairs q t) +
      bit (Delayed D s q (headCut C y keep w) i j) ≤ bit (Credit E z w q i j) +
        3*(bit (i ∈ fresh C z E s t)+bit (j ∈ fresh C z E s t)+bit (j ∈ light D keep)) := by
  apply combine
  intro h
  have k : i ∉ fresh C z E s t ∧ j ∉ fresh C z E s t ∧ j ∉ light D keep := by
    classical
    simp only [bit] at h
    split_ifs at h <;> grind
  obtain ⟨u,v,l⟩ := k
  have f := recent x₀ u
  have g := recent x₀ v
  refine ⟨fun c => inherit_pair a₀ x₀ a₁ (f ((a₁.active x₀.closed _).mp c.1)) l c,
    ?_,fun d => delaying a₀ x₀ o (f (x₀.final.persists.grow
      (lt_of_le_of_lt (Nat.zero_le _) d.2.2.1))) l d,?_,?_,?_⟩
  · intro r
    obtain ⟨x,z,t⟩ := Power.mem.mp r
    change q i = - q j at t
    exact ⟨(mem_fixed.mp (f x)).1,.inr ⟨by omega,.inl (mem_fixed.mp (g z)).1⟩⟩
  · intro c r
    obtain ⟨_,z,t⟩ := Power.mem.mp r
    change q i = - q j at t
    have n := (new_pin x₀ a₁ c (by omega)).1
    exact (a₁.strict i j c.1 (by omega)).1 ((a₁.active x₀.closed _).mpr z)
  · exact fun c d => not_charged x₀ a₁ (f ((a₁.active x₀.closed _).mp c.1)) c d
  intro r d
  obtain ⟨_,z,_⟩ := Power.mem.mp r
  obtain ⟨_,_,_,a⟩ := x₀.prior
  exact (a.clean.valid.eligible (carry x₀ (g z)).2.1).active d.1

end Bound

end
end FastLDMI.Gliding
