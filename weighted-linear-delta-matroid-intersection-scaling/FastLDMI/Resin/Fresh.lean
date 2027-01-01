import FastLDMI.Resin.Rod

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


include v y₀ p l₀ c j₀

theorem singleton : Fits O (e::W) (start i e r) := by
  have y : Has (e::W) i := at_head.mpr (.inl p)
  have a := (v.visible i p).2.2.2.1 j₀
  have k := v.hue y₀ l₀ c p j₀
  refine ⟨y,y,le_rfl,a,a,k,k,?_⟩
  intro u n
  by_cases t : u = i
  · subst u;exact ⟨y,le_rfl,le_rfl,k⟩
  simp [start,Function.update_of_ne t] at n

include before
theorem extend (t : Fits O W z) (d : z.key = r.key) :
    Fits O (e::W) (grow i e r z) := by
  have y : Has (e::W) i := at_head.mpr (.inl p)
  have a := (v.visible i p).2.2.2.1 j₀
  have k := v.hue y₀ l₀ c p j₀
  have m := (before _ p z.stop t.stop).le
  refine ⟨y,at_head.mpr (.inr t.stop),m,a,t.right,k,t.last.trans (congrArg O.price d),?_⟩
  intro u n
  by_cases b : u = i
  · subst u;exact ⟨y,m,le_rfl,k⟩
  simp only [grow,Function.update_of_ne b] at n
  obtain ⟨b,q,_,d'⟩ := t.scope u n
  exact ⟨at_head.mpr (.inr b),q,(before _ p _ b).le,d'.trans (congrArg O.price d)⟩

omit c j₀ in
theorem order_one (j : Fits O W z)
    (k : ∀ x, O.done z.start x → O.src x r.key = 0) (q : Trail O S b W) :
    precedes O (start i e r) z := by
  refine ⟨before _ p _ j.start,fun x d => ?_⟩
  obtain ⟨u,l,_⟩ := v.visible i p
  have z' := q.back j.start d
  have h := (v.form y₀ l₀ p x (u ▸ v.shrink _ z')).mp (l ▸ z')
  simpa [k x d] using h


end
end FastLDMI.Resin
