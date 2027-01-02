import NR53.ContactProduct
import NR15.Root.MdCap
import NR15.Root.MdFrontier
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred Matrix Finset Skew Module
open scoped Classical
variable {I F : Type} [Field F] [Fintype I] [DecidableEq I]
    {p π s : I → ℤ} {j : I} {l m : ℤ} {L : Set I}
    {α : Structure I} {ρ : I → I} {o : ℕ} {r : Bool} {chk : Check F I}
local notation "D" => NR53.Wedge.Ext F (I → F)

open NR53.Contacts

theorem fixed_column (j : I) (x : I → F) : rebase j (axis F j) x = x := by
  funext i
  by_cases h : i = j
  · subst i
    rw [rebase_same,axis_dot]
  exact rebase_other h _ _

theorem fixed_push (j : I) (x : D) : push (rebase j (axis F j)) x = x := by
  induction x using Wedge.induction with
  | scalar => simp
  | add _ _ g h => rw [map_add,g,h]
  | left _ _ h => rw [map_mul,push_gen,fixed_column,h]

theorem fixed_lift (j : I) (h : axis F j j = 1) :
    liftAt NR53.Contacts.emptyForm j (axis F j) h = LinearEquiv.refl F D := by
  apply LinearEquiv.ext
  intro x
  change push (rebase j (axis F j)) (NR53.Contacts.emptyForm.C x) = x
  rw [NR53.Contacts.empty,fixed_push]

theorem fixed_peak (p : I → ℤ) (j : I) (x : D) :
    Spin.peak p NR53.Contacts.emptyForm j (axis F j) x = focus j x := by
  have a : atPrice p j (axis F j) = axis F j := by
    funext i
    by_cases h : i = j
    · subst i; simp [atPrice]
    simp [atPrice,axis,h]
  have b : exactForm p NR53.Contacts.emptyForm = (NR53.Contacts.emptyForm : Form F (I → F)) := by
    apply physical_unique
    ext i k
    change (exactForm p (NR53.Contacts.emptyForm : Form F (I → F))).val (axis F i) (axis F k) = (0:F)
    simp [exactForm,matrix_at,tightMatrix,NR53.Contacts.emptyForm]
  change focus j (push (rebase j (atPrice p j (axis F j))) ((exactForm p NR53.Contacts.emptyForm).C x)) = _
  rw [a,b,NR53.Contacts.empty,fixed_push]

theorem fixed_leaf (p s : I → ℤ) (j : I) (L : Set I) :
    installed (leaf F p s j L) p NR53.Contacts.emptyForm j (axis F j) = leaf F p s j L := by
  have fix {w b : ℤ} {x y : D} (e : leaf F p s j L w b x y) :
      Spin.peak p NR53.Contacts.emptyForm j (axis F j) y = y := by
    rw [fixed_peak]
    rcases e with ⟨_,_,_,rfl⟩|⟨i,_,_,_,_,rfl,rfl⟩
    · exact focus_empty _
    simpa [term,word,basisElt] using (focus_pair (F:=F) j i j)
  funext w b x y
  apply propext
  constructor
  · rintro ⟨z,t,g,rfl,rfl⟩
    change leaf F p s j L w b (push (rebase j (axis F j)) (NR53.Contacts.emptyForm.C z)) _
    rw [NR53.Contacts.empty,fixed_push,fix g]
    exact g
  · intro h
    refine ⟨x,y,h,?_,fix h⟩
    change push (rebase j (axis F j)) (NR53.Contacts.emptyForm.C x) = _
    rw [NR53.Contacts.empty,fixed_push]

theorem fixed_price (p s : I → ℤ) (j : I) (L : Set I) (m : ℤ) :
    leaf F (stretch p j m) s j L = leaf F p s j L := by
  have a (i : I) (h : i ≠ j) : stretch p j m i + stretch p j m j = p i + p j := by
    simp only [stretch,ite_eq_right h.symm,ite_true]
    omega
  funext w b x y
  apply propext
  simp only [leaf]
  constructor
  · rintro (h|⟨i,l,n,e,t⟩)
    · exact Or.inl h
    exact Or.inr ⟨i,l,n,e.trans (a i n),t⟩
  · rintro (h|⟨i,l,n,e,t⟩)
    · exact Or.inl h
    exact Or.inr ⟨i,l,n,e.trans (a i n).symm,t⟩

theorem virtual_rise
    (pos : 0 < m) (more : m < l)
    (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
    (v : ∀ i ∈ α.zone, π i = stretch p j (-m) i) (odd : ∀ i, s i % 2 = 1)
    (entry : chk o α.zone π (stretch p j (-m)) s m j (axis F j) (LinearEquiv.refl F D)) :
    Upper.Kept chk r o (.rise m (.cut (l-m) α)) ρ π p s
      (leaf F p s j α.zone) (LinearEquiv.refl F D) := by
  have h : axis F j j = 1 := by simp [axis]
  have support (i : I) (e : axis F j i ≠ 0) : i = j := by
    by_contra n
    exact e (by simp [axis,n])
  have undo : stretch (stretch p j (-m)) j m = p := by
    funext i
    unfold stretch
    split <;> omega
  have child : Upper.Kept chk r o (.cut (l-m) α) ρ π (stretch p j (-m)) s
      (leaf F (stretch p j (-m)) s j α.zone) (LinearEquiv.refl F D) :=
    .cut (by omega) pin names v odd
  have b : Upper.Kept chk r o (.rise m (.cut (l-m) α)) ρ π
      (stretch (stretch p j (-m)) j m) s
      (installed (leaf F (stretch p j (-m)) s j α.zone) (stretch p j (-m))
        NR53.Contacts.emptyForm j (axis F j))
      ((LinearEquiv.refl F D).trans (liftAt NR53.Contacts.emptyForm j (axis F j) h)) := by
    refine .raise child pos pin ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i e; rw [support i e]; exact ⟨le_rfl,rfl⟩
    · intro i k e; exact False.elim (e rfl)
    · intros; rfl
    · intros; rfl
    · intro i n; by_contra e
      exact n (by rw [support i e]; exact pin)
    · intro _ i e; rw [support i e]; omega
    · intro t _
      rw [fixed_leaf,← fixed_price (stretch p j (-m)) s j α.zone t]
      exact leaf_exposed odd
    · rw [fixed_lift]
      exact entry
  rw [undo,fixed_leaf,fixed_price,fixed_lift] at b
  exact b

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
