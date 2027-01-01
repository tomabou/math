import FastLDMI.Blocking.Closure

/-!
A two-coordinate child cannot be mixed with another nonempty word.
The complementary entrance of its own block occurs at the same high
grade. It is already forced by the consumed prefix. In particular
there is no additional selection rule at an odd centre.
-/

namespace FastLDMI.Blocking.Ladder
open LDMI Finset Layers

variable {C U V K : Type} [Field K] [DecidableEq U]
    {l : Ladder C U} {c : C} {k : ℕ} {x y : U} {P : Finset U}
    {R : Records U K} {rows : U → Word V K} {b : C → ℤ} {t : ℤ}

structure Bands (l : Ladder C U) (R : Records U K) (rows : U → Word V K)
    (b : C → ℤ) : Prop where
  even : ∃ h : ℤ, R.D = 2*h
  entranceLevel : ∀ ⦃c k⦄, l.Stage c k → R.g (l.atStep c k) = R.D-b c-2*k
  exitLevel : ∀ ⦃c k⦄, l.Stage c k → ∀ ⦃y⦄, y ∈ l.q.Y → l.q.head y = l.atStep c k →
    R.g y = b c + 2*((k:ℤ)+1)
  direct : ∀ ⦃x⦄, x ∈ l.q.X → Word.Simple (rows x)
  cap : ∀ ⦃c k⦄, l.Stage c k → ∀ ⦃y⦄, y ∈ l.q.Y → l.q.head y = l.atStep c k →
    ¬Word.Simple (rows y) → R.g y + b c + 2 ≤ R.D

omit [DecidableEq U] in
theorem Bands.fold (v : l.Bands R rows b) (s : l.Stage c k) (m : y ∈ l.q.Y)
    (e : l.q.head y = l.atStep c k) (w : ¬Word.Simple (rows y)) (hi : R.D+1 ≤ 2*R.g y) :
    ∃ j, 0 < j ∧ j ≤ k ∧ R.g (l.atStep c j) = R.g y := by
  have g := v.exitLevel s m e
  have c' := v.cap s m e w
  obtain ⟨h,eq⟩ := v.even
  let j := (h-b c-(k:ℤ)-1).toNat
  have low : 0 < j := by unfold j; omega
  have mid : j ≤ k := by unfold j; omega
  refine ⟨j,low,mid,?_⟩
  rw [v.entranceLevel (s.early mid)]
  unfold j
  omega

theorem Wiring.visible (w : l.Wiring R rows) (e : x ∈ R.E) (k : rows x ≠ none) :
    x ∈ l.q.base := by
  rw [w.partition,Selector.quad] at e
  rcases mem_union.mp e with t|t
  · exact t
  obtain ⟨i,m,rfl⟩ := mem_image.mp t
  exact False.elim (k (w.hidden m))

variable [DecidableEq V] [Fintype U] [Fintype V]

theorem Wiring.thin (w : l.Wiring R rows) (v : l.Bands R rows b)
    (g : R.Gold t x y P) (hx : rows x ≠ none) (hy : rows y ≠ none) :
    Word.Simple (rows y) := by
  by_contra n
  have d := w.closed_gold g hx hy
  have m := w.visible (g.group.sub g.right) hy
  have my := (mem_union.mp m).resolve_left (fun h => n (v.direct h))
  obtain ⟨c,k,s,e⟩ := w.allX _ (w.inX my)
  obtain ⟨j,hj,le,eq⟩ := v.fold s my e.symm n (by rw [g.ylevel]; exact g.high)
  have p := d.prior s (by rw [e]; exact d.selected.mem g.right my) le
  have z := w.blind (s.early le) (.inl hj.ne')
  have a : l.atStep c j ≠ x := fun e => hx (e ▸ z)
  have b : l.atStep c j ≠ y := fun e => hy (e ▸ z)
  have r := g.other (show l.atStep c j ∈ P \ {x,y} from by grind)
  rw [eq,g.ylevel] at r
  exact lt_irrefl _ r

theorem Wiring.fits (w : l.Wiring R rows) (v : l.Bands R rows b) (o : U) :
    FitPair R o rows where
  ok := by
    intro t u x y _ _ g _
    obtain ⟨P,q⟩ := g
    by_cases h : rows y = none
    · exact .inl h
    apply Or.inr
    by_cases e : rows x = none
    · exact .inl e
    exact .inr ⟨w.thin v q e h,w.thin v q.reverse h e⟩

end FastLDMI.Blocking.Ladder
