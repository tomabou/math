import FastLDMI.Resin.Prepare

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Resin
open Global.Finder Jet
noncomputable section

variable {V K : Type} [Field K] {i j h k : V} {x : V → K}
    {s : Slots V} {q : V → ℤ} {J : List V} {u : Record V K}
    {l m n a b : ℕ} {z y : Rod V K} {D E : List (Rod V K)}

variable {O : Layout V K} {e : Note V K} {W T : List (Note V K)}
    {R S : (V → K) → Prop}

variable {r t : Tip K} {ξ : ℕ → K}

variable {v : Link O R S e a b} {g : Trail O S b W}
    {w : Ready O W D} {y₀ : Holds O R a r}
    {before : ∀ i, e.arm = some i → ∀ j, Has W j → O.slots.height j < O.slots.height i}

variable [DecidableEq V] [DecidableEq K]
    {p : e.arm = some i} {l₀ : r.factor ≠ 0}
    {c : tint O} {j₀ : e.coeff ≠ 0}


/-- On descent, follow the scalar multiples of the surviving source.
On return, adjacent uses of the same source are coalesced. -/
def rods : List (Note V K) → Tip K → List (Rod V K)
  | [],_ => []
  | e::W,r => match enable e with
    | none => rods W (advance e r)
    | some i => let t := select e r; add i e t (rods W (advance e t))

def zero (K : Type) [Field K] : Tip K := ⟨0,0⟩

include c

theorem Trail.complete (d : Trail O R a W) (t : Holds O R a r) :
    Ready O W (rods W r) ∧ carry O r (rods W r) := by
  induction d generalizing r with
  | nil =>
    simp only [rods]
    exact ⟨⟨by simp,by simp,by simp⟩,fun _ => .inr (by simp)⟩
  | @cons R S e a b W h u o ih =>
    rw [rods]
    cases p : enable e with
    | none =>
      obtain ⟨w,f⟩ := ih (h.step t)
      exact ⟨skip (v:=h) (y₀:=t) (before:=o) (w:=w) p,h.previous t u w f⟩
    | some i =>
      have k := h.select_ok t
      obtain ⟨w,f⟩ := ih (h.step k)
      have m := h.previous k u w f
      refine ⟨push (v:=h) (y₀:=k) (before:=o) (w:=w) (g:=u) (c:=c) p (select_live e r) m,?_⟩
      intro b
      simp only [select,if_neg b]
      exact .inl (holds_key ..)

theorem Trail.ready (d : Trail O R a W) : Ready O W (rods W (zero K)) :=
  (d.complete (c:=c) (fun n => False.elim (n rfl))).1


end
end FastLDMI.Resin
