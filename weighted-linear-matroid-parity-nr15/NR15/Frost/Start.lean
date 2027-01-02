import NR15.Frost.Cross
import NR15.Frost.Edge
import NR15.Frost.Reuse
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}

theorem initial (τ₀ : Shelf s p h j L P₀) (y : Painted b s)
    (d : ∀ i ∈ L, TrueDepth (h i)) (t : Phys.Tree Q root h j L u₀)
    (r : Represents L Q u₀ C) (f : Picture b L C v) (a : Stable L u₀) :
    Ice b h j L (fun i => (h i).2.1) v := by
  induction τ₀ generalizing C u₀ v with
  | @flat p h j L P m _ e _ =>
    exact .leaf (fun i l => ⟨(d i l).head.mp (e i l),(d i l).head.mp (e i l)⟩)
  | @high p h j L P B₀ l m _ _ _ _ e w _ _ _ ih =>
    obtain ⟨u₁,z₀⟩ := t.opened e w
    have x₀ := unfold_at r z₀
    let C₀ := Uncut.change C (B₀.lift j)
    have s₁ (i) (l : i ∈ L) : link h i = B₀.pin i := by rw [link,e.head _ l,tag_fin]
    refine .cold (v':=display C₀) (fun i l => ⟨e.exists_at _ l,rfl⟩)
      ⟨m,undo_dark y e w,fun i a g k c => (shown b L C₀ _ a g _ c).trans
        (undo_eq y e w f m a g c),?_⟩ ?_
    · intro i u h₀ k s
      rw [e.entry _ u _ s,s₁ _ u,s₁ _ s,shown b L C₀ _ u h₀ _ s]
      split
      · exact w.distinct _ u _ s (by assumption)
      exact (cross a w z₀ x₀ u s (by assumption)).symm
    intro i u
    have k := w.child i u
    have g := w.subset _ k
    have c : sub h L (link h i) = B₀.cell (B₀.pin i) := by
      ext l
      exact ⟨fun p => (s₁ l p.1).symm.trans (p.2.trans (s₁ i u)),
        fun p => ⟨g p,(s₁ l (g p)).trans ((show B₀.pin l = B₀.pin i from p).trans
          (s₁ i u).symm)⟩⟩
    have b₁ := ih _ k (fun l s => Ridge.prior d e l (g s)) (z₀.trees _ k)
      (C:=C₀) (fun l s i s' => x₀ _ (g s) _ (g s')) (shown b _ C₀) (below a w z₀ u)
    rw [c,s₁ _ u]
    exact b₁.reuse (fun l t => ⟨(e.from_old _ (g t)).height,(e.from_old _ (g t)).cells⟩)
      (fun l t => (e.from_old _ (g t)).height) (fun _ _ _ _ _ => rfl)


end NR15.Frost
