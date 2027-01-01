import FastLDMI.Window.Bound.Lengthen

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

include a₀ x₀

theorem delaying (o : Main E) (v : i ∈ fixed C z E s)
    (l : j ∉ light D keep) (d : Delayed D s q (headCut C y keep w) i j) :
    Credit E z w q i j := by
  have n : j ∉ solid E z := by
    intro a
    have t := durable a₀ x₀ a
    rw [d.1] at t; contradiction
  have k : (w (E.hub j)).cut < z.stamp i := by
    by_contra! a
    exact d.2.2.1.not_ge (cutoff a₀ x₀ v l a)
  exact ⟨(mem_fixed.mp v).1,.inr ⟨by rw [d.2.2.2];omega,
    .inr ⟨n,quiet a₀ x₀ o d,k⟩⟩⟩

include a₁

theorem inherit_pair (v : i ∈ fixed C z E s) (l : j ∉ light D keep)
    (x : Credit E₁ z₁ w₁ q₁ i j) : Credit E z w q i j := by
  refine ⟨(mem_fixed.mp v).1,?_⟩
  by_cases n : 0 < q i + q j
  · exact .inl n
  have u := a₁.advance i j x.1
  have r : q i + q j = 0 :=
    le_antisymm (le_of_not_gt n) ((x.2.elim (fun k => k.le) (fun k => k.1.ge)).trans u)
  obtain ⟨_,p,b,h⟩ := new_pin x₀ a₁ x r
  obtain ⟨_,_,_,m⟩ := x₀.prior
  have g₀ : j ∉ solid E z := by
    intro d
    have k := x₀.final.full m.clean.valid (durable a₀ x₀ d)
    rw [b] at k;contradiction
  refine .inr ⟨r,.inr ⟨g₀,by rwa [m.book.opens.source] at p,?_⟩⟩
  by_contra! k
  have r₀ := cutoff a₀ x₀ v l k
  rw [headCut,Function.comp_apply,m.book.now.hub] at r₀
  have p₀ := x₀.advance _ (m.book.opens.lifted.fix j)
    ((State.has_tag (x₀.context.valid.shape.star j)).1.trans b)
  exact h.not_ge (pin_transmit x₀ a₁ v b (r₀.trans p₀))

end Bound

end
end FastLDMI.Gliding
