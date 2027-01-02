import NR15.Flag.RTDiscard


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Skew NR15.Height NR15.Tier.Track Module
open Finset
open scoped Classical
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Wedge.Ext F (I → F)
variable {θ η : Option ℤ} {a b l w u d : ℤ}
  {p q s π ρ : I → ℤ} {X Y Z : List I}
variable [DecidableEq I] [Fintype I]
variable {x y z : Wedge.Ext F (I → F)} {A : Form F (I → F)} {L : Set I}
  {α β : Spin.Structure I} {H : Form F (I → F)}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {P : FamilyOut F I} {r : Bool}

variable {i j k : I}

/-- At the final slot containing the flip, every nonvanishing leading
two-form contains its center. The other factors are inactive. -/
theorem last_peak (h : Kept κ.Known r m α π p s P B)
    (o : ∀ i, s i % 2 = 1) (u : Pick α X) (g : m ≤ t) (d : t+1 = m+α.nodes)
    (r₀ : ∀ i ∈ X, κ.zone t i) (v : (κ.flags t).1 = (κ.axes j).val) :
    ∃ y, Exposure p s (weight π X) (weight s X) (raw B X) y ∧
      focus j y = y ∧ OnAxes {i | κ.zone t i} (raw B X) := by
  induction h generalizing X with
  | void | pair => rw [Spin.Structure.nodes] at d; omega
  | @merge m α β π p s P Q B E h k e ih ik =>
    cases u with
    | @both _ _ X Y a b =>
      rw [Spin.Structure.nodes,← Nat.add_assoc] at d
      rcases lt_or_ge t (m+α.nodes) with f|f
      · have y₀ : Y = [] := by
          by_contra l
          obtain ⟨i,w⟩ := List.exists_mem_of_ne_nil _ l
          exact Set.disjoint_left.mp e
            (h.taped.span.inside t g f i (r₀ _ (List.mem_append.mpr (.inr w))))
            (b.belongs _ w)
        subst Y
        rw [join h.clean.built.confined k.clean.built.confined e a b,
          raw_nil k.clean.built.confined,mul_one,List.append_nil]
        exact ih o a g (by omega) (fun i w => r₀ _ (List.mem_append.mpr (.inl w)))
      have x₀ : X = [] := by
        by_contra l
        obtain ⟨i,w⟩ := List.exists_mem_of_ne_nil _ l
        exact Set.disjoint_left.mp e (a.belongs _ w)
          (k.taped.span.inside t f (by omega) i (r₀ _ (List.mem_append.mpr (.inl w))))
      subst X
      rw [join h.clean.built.confined k.clean.built.confined e a b,
        raw_nil h.clean.built.confined,one_mul,List.nil_append]
      exact ik o b f d (fun i w => r₀ _ (List.mem_append.mpr (.inr w)))
  | @raise m α π p s P B l i z h₁ A h pos held allow legal off cross small _ _ entry ih =>
    cases u with
    | high u =>
      rw [Spin.Structure.nodes,← Nat.add_assoc] at d
      obtain rfl := Nat.succ.inj d
      obtain rfl : i = j := κ.axes.injective (Fin.ext (entry.pin.symm.trans v))
      obtain ⟨y,q⟩ := (h.clean.built.reads (weight π X) (weight s X) (raw B X)).mpr
        ⟨_,u,rfl,rfl,rfl⟩
      refine ⟨_,lifted legal allow (h.clean.built.good.sound.bound q).1 o
        (mod_two _ o _ (even u)) pos,focus_fixed _ _,?_⟩
      have p₀ := h.clean.built.confined.thenOp (isolated held off small (v:=z) (h:=h₁))
      have v₀ := raw_on p₀ u
      rw [show {i | κ.zone (m+α.nodes) i} = α.zone from Set.ext entry.area]
      exact v₀
  | adjust h odd eq ih =>
    obtain ⟨y,z,a,w⟩ := ih odd u g d r₀
    have q₀ := reset_outside z (raw_on h.clean.built.confined u)
      (fun i e => (eq i e).2.1) (fun i e => (eq i e).2.2)
    rw [Rule.reweight X _ _ (fun j b => (eq j (u.belongs j b)).1),
      Rule.reweight (p:=_) (q:=_) X (fun j b => (eq j (u.belongs j b)).2.2)] at q₀
    exact ⟨_,q₀,a,w⟩


end NR15.Flag.RT
