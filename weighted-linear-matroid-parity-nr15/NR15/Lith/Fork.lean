import NR15.Lith.Path

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}

open NR15.Height
variable {f : Ext F (I → F) →ₗ[F] F} {w' b' : ℤ} {y' : Ext F (I → F)}

theorem through (g : Confined B α.zone) (u : Confined E β.zone)
    (d : Disjoint α.zone β.zone) (a : Pick α X) (b : Pick β Y) (m : OnAxes α.zone x) :
    (B.trans E) (term F (X++Y).reverse * x) =
      B (term F X.reverse * x) * E (term F Y.reverse) := by
  have h : OnAxes α.zone (term F X.reverse) :=
    term_in (fun i v => a.belongs i (List.mem_reverse.mp v))
  have v : OnAxes α.zoneᶜ (term F Y.reverse) :=
    term_in (fun i v => Set.disjoint_left.mp d.symm (b.belongs i (List.mem_reverse.mp v)))
  have l := (g.inside (Set.Subset.refl _) (h.product m)).more
    (show α.zone ⊆ β.zoneᶜ from fun _ e => Set.disjoint_left.mp d e)
  rw [LinearEquiv.trans_apply,List.reverse_append,
    show term F (Y.reverse++X.reverse) = _ from word_append _ _ _,
    mul_assoc,g.remote.product v,← b.central,u.remote.product l]

theorem Quiet.turn (t : Quiet f (.merge α β) π p s (B.trans E) (X++Y))
    (g : Confined B α.zone) (u : Confined E β.zone)
    (d : Disjoint α.zone β.zone) (a : Pick α X) :
    Quiet f (.merge β α) π p s (E.trans B) (Y++X) := by
  intro x m w b c e v
  refine t x (m.more (by rw [Structure.zone,Structure.zone,Set.union_comm]))
    w b (by simpa only [weight,List.map_append,List.sum_append,add_comm] using c) e ?_
  rw [LinearEquiv.trans_apply,g.commute d u.inside u.remote,
    List.reverse_append,show term F (Y.reverse++X.reverse) = _ from word_append _ _ _,a.central]
  rw [LinearEquiv.trans_apply,List.reverse_append,
    show term F (X.reverse++Y.reverse) = _ from word_append _ _ _] at v
  exact v

theorem Quiet.left (t : Quiet f (.merge α β) π p s (B.trans E) (X++Y))
    {Q : FamilyOut F I} (g : Confined B α.zone) (u : Built b₀ β π p s Q E)
    (d : Disjoint α.zone β.zone) (a : Pick α X) (b : Pick β Y) :
    Quiet f α π p s B X := by
  intro x m w b' c e v
  obtain ⟨y,q,r⟩ := exposure_pick u b
  have l := v.product q
  rw [zero_mul,← through g u.confined d a b m] at l
  refine t _ (m.more Set.subset_union_left) _ _ ?_ (by omega) l
  simp only [weight,List.map_append,List.sum_append]
  exact add_le_add c le_rfl


end NR15.Lith
