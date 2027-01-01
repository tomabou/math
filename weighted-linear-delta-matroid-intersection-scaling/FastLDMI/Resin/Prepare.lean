import FastLDMI.Resin.Fresh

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


include v y₀ before w

theorem skip (k : enable e = none) : Ready O (e::W) D := by
  refine ⟨fun _ m => (w.good _ m).extend,w.order,?_⟩
  intro i n x h
  rcases at_head.mp n with p|p
  · have y : e.coeff = 0 := by
      by_contra t
      simp [enable,t,p] at k
    obtain ⟨u,l,f,_⟩ := v.visible i p
    rw [←l,f _ (u.symm ▸ h),y,zero_mul,w.extra (absent (before:=before) p),add_zero]
  exact w.response i p x h

include g c
theorem push (f : enable e = some i) (l : r.factor ≠ 0) (m : carry O r D) :
    Ready O (e::W) (add i e r D) := by
  have j : e.coeff ≠ 0 := by
    intro h; simp [enable,h] at f
  have p := (if_neg j : enable e = e.arm).symm.trans f
  have h₁ : Fits O (e::W) (start i e r) :=
    singleton (v:=v) (y₀:=y₀) (p:=p) (l₀:=l) (c:=c) (j₀:=j)
  have h₂ {z} (h : Fits O W z) (t : z.key = r.key) :=
    extend (before:=before) (v:=v) (y₀:=y₀) (p:=p) (l₀:=l) (c:=c) (j₀:=j) h t
  have out {z} (t : z ∈ D) (h : ∀ x, O.done z.start x → O.src x r.key = 0) :=
    order_one (before:=before) (v:=v) (y₀:=y₀) (p:=p) (l₀:=l) (w.good _ t) h g
  have r₁ : ∀ k, Has (e::W) k → ∀ x, O.past k x →
      (O.done k x ↔ x k + value (add i e r D) (O.src x) k = 0) := by
    intro k h x y
    rcases at_head.mp h with t|t
    · have : k = i := Option.some.inj (t.symm.trans p)
      subst k
      rw [value_self (w:=w) (before:=before) p]
      exact v.form y₀ l p _ y
    have n : k ≠ i := fun e => absent (before:=before) p (e ▸ t)
    rw [value_other n];exact w.response _ t _ y
  cases D with
  | nil => exact ⟨fun _ t => (List.mem_singleton.mp t).symm ▸ h₁,List.pairwise_singleton ..,r₁⟩
  | cons z D =>
    rw [add] at r₁ ⊢
    split
    · next t =>
      rw [if_pos t] at r₁
      refine ⟨fun y h => ?_,?_,r₁⟩
      · rcases List.mem_cons.mp h with rfl|d
        · exact h₂ (w.good z (.head _)) t
        exact (w.good y (.tail _ d)).extend
      obtain ⟨a,b⟩ := List.pairwise_cons.mp w.order
      exact List.pairwise_cons.mpr ⟨fun y d => a y d,b⟩
    next t =>
      rw [if_neg t] at r₁
      have n := (m l).resolve_left (by rintro ⟨y,E,q,f⟩;cases q;contradiction)
      refine ⟨fun y h => ?_,List.pairwise_cons.mpr ⟨fun y h => out h (n y h),w.order⟩,r₁⟩
      rcases List.mem_cons.mp h with rfl|t
      · exact h₁
      exact (w.good _ t).extend


end
end FastLDMI.Resin
