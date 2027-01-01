import FastLDMI.Global.Windowed.Join

/-! # One invocation produces a valid sweep on any admissible forest -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Windowed
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}


theorem from_fork (g : Licensed c₀ ω solver) (a₀ : Good P)
    (v : Prepared c₀.v c₀.γ c₀.d C h x φ l p)
    (m : Live P (fork C h q l φ x a)) (f : ¬Active keep (fork C h q l φ x a))
    (t : Types s C x.m)
    (k : ∀ i ∈ sons C x.m, Related c₀ ω solver P keep (family C x.m x.q a i) (z i)) :
    Related c₀ ω solver P keep (fork C h q l φ x a)
      (Manual.parent u C h q (.fork l φ x a) p :: s.flatMap z) := by
  obtain ⟨L,y⟩ := lower_tree m
  have a := Seek.Form.fork (u:=u) (a:=a) (q:=q) v y.toSurface
  refine combine g a₀ a m f ?_ ?_
  · intro R₀ F₀ x
    obtain ⟨_,d,b,e⟩ := to_partial g.deposit y t k x
    exact ⟨_,d,(partial_fork f).mpr b,e⟩
  intro R₀ F₀ x
  exact to_full g.deposit y t k ((partial_fork f).mp x)

theorem active_cases (_ : ClosedUnder keep A) : Active keep A ∨ ¬ Active keep A := Classical.em _

theorem related (g : Licensed c₀ ω solver) (a₀ : Good P)
    (v : Outline c₀.v c₀.γ c₀.d u A S) (m : Live P A) (p : ClosedUnder keep A) :
    Related c₀ ω solver P keep A S := by
  induction v with
  | point h =>
    rcases active_cases p with t|t
    · exact held (u:=0) (.point h) m p t
    exact from_leaf g a₀ .point m t trivial
  | pair c h =>
    rcases active_cases p with t|t
    · exact held (u:=0) (.pair c h) m p t
    exact from_leaf g a₀ (.pair c) m t trivial
  | fork c w y r z ih =>
    rcases active_cases p with t|t
    · exact held (.fork c w y r z) m p t
    exact from_fork g a₀ y m t r.1
      fun _ k => ih _ k (m.child k).1 (p.smaller (.fork k (.self _)))

theorem sweep_down (g : Licensed c₀ ω solver) (a₀ : Good P)
    (u : Forest P (inside C) T L) (r : Cascade keep C T)
    (p : Whole c₀.v c₀.γ c₀.d C T S) (y : Mounted c₀ R₀ F₀ C T) :
    ∃ F₁, Sweep false c₀ ω solver P keep S R₀ F₀ R₀ F₁ ∧ Ready c₀ keep R₀ F₁ C T := by
  obtain ⟨s,z,t,k,rfl⟩ := p.layout
  obtain ⟨F₁,d,e,_⟩ := to_partial g.deposit u t
    (fun i h => related g a₀ (k i h) ⟨_,child_real u.stored h⟩ (r.closed ⟨i,h,.self _⟩)) y
  exact ⟨_,d,e⟩

theorem sweep_up (g : Licensed c₀ ω solver) (a₀ : Good P)
    (u : Forest P (inside C) T L) (r : Cascade keep C T)
    (p : Whole c₀.v c₀.γ c₀.d C T S) (y : Ready c₀ keep R₀ F₀ C T) :
    ∃ R₁ F₁, Sweep true c₀ ω solver P keep S R₁ F₁ R₀ F₀ ∧ Mounted c₀ R₁ F₁ C T := by
  obtain ⟨s,z,t,k,rfl⟩ := p.layout
  obtain ⟨R₁,F₁,d,e,_⟩ := to_full g.deposit u t
    (fun i h => related g a₀ (k i h) ⟨_,child_real u.stored h⟩ (r.closed ⟨i,h,.self _⟩)) y
  exact ⟨_,_,d,e⟩

end
end FastLDMI.Global.Windowed
