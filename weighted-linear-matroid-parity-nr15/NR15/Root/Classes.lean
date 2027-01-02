import NR15.Root.Norm

/-! A disjoint-set cache certifies proportionality locally to an
interval. Only successful comparisons ever install a certificate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {U V W : Finset ℕ} {x y z : F} {i j k : ℕ}
  {d : Data} {r : Mem ℕ}

structure Classes (A : Grid F) (U V : Finset ℕ) (d : Data) (r : Mem ℕ) : Prop where
  good : Good U d r
  trueEq : ∀ i ∈ U, ∀ j ∈ U, r i = r j → Proportional A V i j

def count (U : Finset ℕ) (r : Mem ℕ) := (U.filter fun j => r j = j).card

@[simp] theorem fresh_count (U : Finset ℕ) : count U id = U.card := by simp [count]

theorem Classes.fresh (A : Grid F) (U V : Finset ℕ) : Classes A U V zero id := by
  refine ⟨initial _,?_⟩
  intro i _ j _ e
  change i = j at e
  subst j
  exact Proportional.refl ..

theorem Classes.restrict (h : Classes A U V d r) (m : W ⊆ V) :
    Classes A U W d r :=
  ⟨h.good,fun _ a _ b e => (h.trueEq _ a _ b e).restrict m⟩

theorem Classes.merge (h : Classes A U V d r) (m : i ∈ U) (n : j ∈ U)
    (e : Proportional A V i j) :
    Classes A U V (Forest.merge d (r i) (r j)) (after d r (r i) (r j)) := by
  refine ⟨h.good.merge (h.good.root _ m) (h.good.root _ n) (h.good.fixed _ m)
    (h.good.fixed _ n),?_⟩
  intro l a k b f
  rcases (after_iff ..).mp f with g|⟨u,v⟩|⟨u,v⟩
  · exact h.trueEq _ a _ b g
  · exact ((h.trueEq _ a _ m u).trans e).trans (h.trueEq _ n _ b v.symm)
  exact ((h.trueEq _ a _ n u).trans e.symm).trans (h.trueEq _ m _ b v.symm)

theorem redirect_count (h : Good U d r) (m : i ∈ U) (n : j ∈ U)
    (u : r i = i) (v : r j = j) (b : i ≠ j) :
    count U (redirect r i j) + 1 = count U r := by
  have y : (U.filter fun k => redirect r i j k = k) = (U.filter fun k => r k = k).erase i := by
    ext k
    rw [mem_filter,mem_erase,mem_filter]
    unfold redirect
    split <;> grind
  unfold count
  have p : i ∈ U.filter (fun k => r k = k) := mem_filter.mpr ⟨m,u⟩
  rw [y,card_erase_add_one p]

theorem merge_count (h : Good U d r) (m : i ∈ U) (n : j ∈ U)
    (b : r i ≠ r j) : count U (after d r (r i) (r j)) + 1 = count U r := by
  unfold after
  rw [ite_eq_right b]
  split
  · exact redirect_count h (h.root _ m) (h.root _ n) (h.fixed _ m) (h.fixed _ n) b
  exact redirect_count h (h.root _ n) (h.root _ m) (h.fixed _ n) (h.fixed _ m) b.symm

end NR15.Root.DNS.RangeCheck
