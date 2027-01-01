import FastLDMI.Resin.Vector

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

variable {d : Axis V}


theorem Trail.past (d : Trail O R a W) (t : Has W i) (m : O.done i x) : O.past i x := by
  induction d with
  | nil => exact False.elim (not_nil t)
  | cons v _ _ ih =>
    rcases at_head.mp t with y|y
    · obtain ⟨r₀,s₀,_⟩ := v.visible i y
      exact r₀ ▸ v.shrink _ (s₀.symm ▸ m)
    exact ih y

theorem Ready.keys (d : Trail O R a W) (v : Ready O W D) (h : z ∈ D) :
    ∃ x, O.src x z.key ≠ 0 := by
  obtain ⟨x,t,n⟩ := (v.good _ h).left
  have y := v.response _ (v.good _ h).start _ (d.past (v.good _ h).start t)
  refine ⟨x,fun b => n ?_⟩
  suffices value D (O.src x) z.start = 0 by simpa [this] using y.mp t
  unfold value
  refine List.sum_eq_zero ?_
  intro k m
  obtain ⟨z',l,rfl⟩ := List.mem_map.mp m
  by_cases w : z'.coeff z.start = 0
  · rw [w,zero_mul]
  have u := (v.good _ h).order
  have g := ((v.good _ l).scope z.start w).2
  obtain ⟨P,T,rfl⟩ := List.mem_iff_append.mp h
  rcases List.mem_append.mp l with e|e
  · have a := (v.order.rel_of_mem_append e (List.mem_cons_self ..)).1
    exact False.elim (not_lt.mpr g.1 a)
  rcases List.mem_cons.mp e with rfl|e
  · rw [b,mul_zero]
  have a := ((List.pairwise_cons.mp (List.pairwise_append.mp v.order).2.1).1 _ e).1
  exact False.elim (not_lt.mpr (u.trans g.2.1) a)

theorem Ready.key_limit (d : Trail O R a W) (v : Ready O W D)
    (p : ∀ x i, O.src x i ≠ 0 → i < n) (h : z ∈ D) : z.key < n := by
  obtain ⟨_,t⟩ := v.keys d h
  exact p _ _ t


end
end FastLDMI.Resin
