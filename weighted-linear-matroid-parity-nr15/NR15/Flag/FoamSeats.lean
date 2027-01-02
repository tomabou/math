import NR15.Flag.Foam
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Foam
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Root.DNS Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {ξ : Mem ℕ}
    {D : Finset (Fin N)} {A : Ids} {d : Bool}
    {ι : Type} {T : ι → ℝ}

theorem mask (w : Paint x s) (i : Fin N) :
    s i = 1 ↔ i.val < Level.count x := by
  rw [w i, TF.tone]
  split <;> simp_all

theorem exact_size (v : Fold.Names A D) (w : Paint x s)
    (d : Bool) (ξ : Mem ℕ) :
    (Mix.get (seats ξ (Level.count x) A) d).1 = #(Bottom.shade x D d) := by
  rw [count v (mask w)]
  apply congrArg Finset.card
  ext i
  cases d <;> simp [Beam.want,Bottom.shade,Fold.black,mask w]

theorem rank (e : D ⊆ Fold.Body p q) (d : Bool) :
    Bottom.shade x D d ⊆ Bottom.shade x (Fold.Body p q) d := by
  cases d
  · exact e
  exact filter_subset_filter _ e

theorem dark (p : Level.Sound N x) (q : Fold.Slot x) :
    Fold.black x (Fold.Body p q) ⊆ Fold.Core p q := by
  intro i u
  obtain ⟨e,f⟩ := mem_filter.mp u
  by_contra h
  obtain ⟨j,r,_,w,_⟩ := Fold.pale_child (mem_sdiff.mpr ⟨e,h⟩)
  exact (w i r).not_gt f

theorem nonempty (e : Fold.Core p q ⊆ D) (d : Bool) :
    0 < #(Bottom.shade x D d) := by
  refine lt_of_lt_of_le (Ridge.positive p q) (card_le_card ?_)
  cases d
  · exact (dark p q).trans e
  intro i u
  exact mem_filter.mpr ⟨e (dark p q u),(mem_filter.mp u).2⟩

variable {E : Pullback F N} {a : Chamber.Cell F N m} {W : Mix.Shelf}
    {q₀ : Fold.Slot x}
structure Seats (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (p : Level.Sound N x) (q : Fold.Slot x) (C : Station.Node F N) (W : Mix.Shelf) : Prop where
  rows : ∀ c, Beam.Lists uid s c C.chart.dom (Mix.get W c)
  width : ∀ c, (Mix.get W c).1 ≤ Ridge.rows p q c
  pos : ∀ c, 0 < (Mix.get W c).1

theorem occupied (v : Fold.Names A D) (w : Paint x s)
    (z : ∀ i : Fin N, ξ i.val = uid i) (inj : Function.Injective uid)
    (u : Ridge.under p q q₀) (f : Fold.Core p q₀ ⊆ D) (g : D ⊆ Fold.Body p q₀)
    {C : Station.Node F N} (e : C.chart.dom = ↑D) :
    Seats s uid p q C (seats ξ (Level.count x) A) := by
  refine ⟨?_,?_,?_⟩
  · rw [e]
    exact listed v (mask w) z inj
  · intro d
    rw [exact_size v w]
    exact (card_le_card (rank g d)).trans u.monotone
  intro d
  rw [exact_size v w]
  exact nonempty f d

end NR15.Flag.Aux.Foam
