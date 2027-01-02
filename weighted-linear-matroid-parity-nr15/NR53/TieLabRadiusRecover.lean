import NR53.TieLabNear
import NR53.MaskWedge
import NR53.RootSets
import NR53.PrintPick
import NR53.SwapFamily
import NR53.WideLabUpperBuild
import NR53.TidySide
import NR53.SwapChoose
import NR53.DunlinRestorePick

/-! Project a graded challenge onto whole root components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.RangeTest
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s t : I → ℤ}
  {P : H → FamilyOut F I} {Q : FamilyOut F I} {L : Set I} {S G : Set H}
  {A B E : Form F (I → F)} {Z : Finset I}
  {w b v d : ℤ} {x y z : Ext F (I → F)}

def zone (R : Hubs D H) (G : Set H) := {i | R.ofAxis i ∈ G}

def probe (A : Form F (I → F)) (Z : Finset I) (L : Set I) :=
  (testAxes A Z).comp (push (mask F L)).toLinearMap

theorem masked (a : Exposure p s w b x y) (L : Set I) :
    Exposure p s w b (push (mask F L) x) (push (mask F L) y) := by
  apply a.transport
  intro i
  rw [mask_axis]
  by_cases h : i ∈ L
  · rw [ite_eq_left h]
    exact Exposure.atom _ _ _
  rw [ite_eq_right h,map_zero]
  exact .zero

theorem probe_eq (a : Exposure p s w b x y) (e : Compatible p s A B)
    (Z : Finset I) (L : Set I) :
    probe B Z L y = if (∑ i ∈ Z, p i)+w = 0
      then vac (A.C (fixedAxes F Z * push (mask F L) x)) else 0 :=
  (((fixed_grade p s Z).product (masked a L)).contract e).scalar.2

theorem probe_ends (R : Hubs D H) (G : Set H) (i : U) :
    push (mask F (zone R G)) (bothEnds R i) =
      if R.tag i ∈ G then bothEnds R i else 0 := by
  rw [bothEnds,map_mul,basisElt,push_gen,basisElt,push_gen,mask_axis,mask_axis]
  by_cases h : R.tag i ∈ G <;> simp [zone,R.own,h,show R.ofAxis (R.tip i) = R.tag i from rfl]

/-! Unselected virtual products disappear under projection. -/
theorem trim_mix (a : Mix (virtuals R) S x) (G : Set H)
    (e : push (mask F (zone R G)) x ≠ 0) :
    Mix (virtuals R) (S ∩ G) (push (mask F (zone R G)) x) := by
  induction a with
  | empty => rw [map_one];exact .empty _
  | @take S h x y v d _ ih =>
    rw [map_mul] at e ⊢
    have b := ih (fun u => e (by rw [u,mul_zero]))
    by_cases w : h ∈ G
    · have j : (S \ {h}) ∩ G = (S ∩ G) \ {h} := by
        ext i
        exact ⟨fun z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩,fun z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩⟩
      rw [j] at b
      refine .take ⟨v,w⟩ ?_ b
      rcases d with rfl|⟨i,rfl,rfl⟩
      · exact Or.inl (map_one _)
      rw [probe_ends,ite_eq_left w]
      exact Or.inr ⟨i,rfl,rfl⟩
    have j : (S \ {h}) ∩ G = S ∩ G := by
      ext i
      exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,fun q => w ((Set.mem_singleton_iff.mp q) ▸ z.2)⟩,z.2⟩⟩
    rw [j] at b
    rcases d with rfl|⟨i,rfl,rfl⟩
    · rwa [map_one,one_mul]
    exact (e (by rw [probe_ends,ite_eq_right w,zero_mul])).elim

/-! Transfer exact nonvanishing to a root test restricted to the selected components. -/
theorem project (r : Skew.Hubs.Shape R p t P) (e : Compatible p t A E)
    (h : ValidAt L Q p s) (f : Compatible p s A B)
    (j : Parallel Q (Join P S)) (k : y ∈ generatedBy Q)
    (u : probe B Z (zone R G) y ≠ 0) :
    ∃ z, Mix (virtuals R) (S ∩ G) z ∧ testAxes E Z z ≠ 0 := by
  have a : ∃ x ∈ tightSet Q, probe B Z (zone R G) x ≠ 0 := by
    by_contra! b
    have f : generatedBy Q ≤ LinearMap.ker (probe B Z (zone R G)) :=
      Submodule.span_le.mpr (fun x h => b x h)
    exact u (f k)
  obtain ⟨x,⟨w,d,z,m⟩,b⟩ := a
  obtain ⟨d',x',m'⟩ := (j w z).mp ⟨d,x,m⟩
  rw [probe_eq (h.sound.bound m).1 f,
    ← probe_eq (m'.bound (fun i _ => r.real i)).1 e] at b
  have g : Submodule.span F (tightSet (Join P S)) = blends F (virtuals R) S := by
    rw [join_span]
    exact swap_parts (fun i _ => (r.real i).span)
  obtain ⟨v,q,t⟩ := (span_detect g (probe E Z (zone R G))).mp ⟨_,⟨_,_,_,m'⟩,b⟩
  refine ⟨_,trim_mix q G ?_,t⟩
  intro eq
  exact t (show testAxes E Z (push (mask F (zone R G)) v) = 0 by rw [eq,map_zero])

/-! Describe a union of whole branches and its exterior subspace. -/
section
open Deferred
variable {α : Structure I} {c : Upper I} {r : Bool}
  {π : I → ℤ} {ρ : I → I} {k i j : I}
  {a : I → F} {g : a j = 1} {W : Set I}
  {A₀ A₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

def UnionOf (α : Structure I) (L : Set I) : Prop :=
  ∀ ⦃i j⦄, α.together i j → i ∈ L → j ∈ L

def Preserves (A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)) (L : Set I) : Prop :=
  ∀ ⦃x⦄, OnAxes L x → OnAxes L (A₀ x)

theorem Preserves.trans (u : Preserves A₀ L) (v : Preserves A₁ L) :
    Preserves (A₀.trans A₁) L := by
  intro x h
  exact v (u h)

theorem preserve_if (u : Confined A₀ W) (v : W ⊆ L ∨ Disjoint W L) :
    Preserves A₀ L := by
  intro x h
  rcases v with a|b
  · exact u.inside a h
  have t := u.remote.product (h.more (fun _ k => Set.disjoint_left.mp b.symm k)) 1
  rw [u.one,mul_one] at t
  rw [t]
  exact h

theorem branch (u : UnionOf (.stretchBy w α) L) :
    α.zone ⊆ L ∨ Disjoint α.zone L := by
  by_cases v : ∃ i ∈ α.zone, i ∈ L
  · obtain ⟨i,m,n⟩ := v
    exact Or.inl fun _ h => u ⟨m,h⟩ n
  exact Or.inr (Set.disjoint_left.mpr fun i h k => v ⟨i,h,k⟩)

theorem below (u : UnionOf (.stretchBy w α) L) : UnionOf α L :=
  fun _ _ h => u (Structure.member h)

/-! A stored ordinary operator preserves any union of its root branches. -/
theorem preserve_built (u : Built r α π p s Q A₀) (v : UnionOf α L) :
    Preserves A₀ L := by
  induction u with
  | void | pair => intro x h;exact h
  | merge _ _ _ a b =>
    exact (a (fun _ _ h => v (Or.inl h))).trans (b (fun _ _ h => v (Or.inr h)))
  | @raise α π p s P A₀ l j a g A _ _ pin _ _ off small _ _ m =>
    exact (m (below v)).trans (preserve_if (isolated (h:=g) pin off small) (branch v))
  | adjust _ _ _ m => exact m v

/-! Preserve that subspace through arbitrary nested virtual cuts. -/
theorem preserve_upper (u : Upper.Build r c ρ π p s Q A₀) (v : UnionOf c.full L) :
    Preserves A₀ L := by
  induction u with
  | real h => exact preserve_built h v
  | cut => intro x h;exact h
  | merge _ _ _ a b =>
    exact (a (fun _ _ h => v (Or.inl h))).trans (b (fun _ _ h => v (Or.inr h)))
  | @raise c ρ π p s P A₀ l j a g A _ _ pin _ _ off small _ _ m =>
    exact (m (below v)).trans (preserve_if (isolated (h:=g) pin off small) (branch v))
  | adjust _ _ _ m => exact m v

/-! Keep the vacuum test and its selected axes through restoration. -/
section
variable {Ω : Set I} {σ q : I → ℤ} {γ ξ : ℤ}
  {Z₀ X Y : List I} {Q₀ : FamilyOut F I}
  {B₀ E₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {K : Form F (I → F)}
variable (u : Replacement α Ω π σ p s γ ξ Q A₀ x Z₀ q t Q₀ A₁ B₀ E₀ X)

section

include u

theorem restored_test (b : Restored α Ω π σ p γ ξ A A₀ Z₀ q K)
    (sep : ∀ i ∈ Z, i ∉ α.zone) (h : vac (K.C (fixedAxes F Z * term F Y.reverse)) ≠ 0) :
    vac (A.C (fixedAxes F Z * rewind B₀ X (A₁ (term F Y.reverse)))) ≠ 0 := by
  have off : OnAxes α.zoneᶜ (fixedAxes F Z) :=
    term_in (fun i hi => sep i (mem_toList.mp hi))
  rw [← u.step.rewind_remote.product off,← u.link.fresh.remote.product off,
    ← u.link.equation,b.equation]
  exact mul_ne_zero h b.nonzero

theorem located_test (m : Preserves A₀ L) (h : Ω ⊆ L) (k : ∀ i ∈ Y, i ∈ L) :
    OnAxes L (rewind B₀ X (A₁ (term F Y.reverse))) := by
  rw [← u.link.equation]
  exact m ((WithinAxes.turning (fun i t => h (u.hidden i t))).back (Set.Subset.refl _)
    (term_in fun i t => k i (List.mem_reverse.mp t)))

end

/-! Evaluate a projected leading response using its actual price. -/
section

include u

theorem response (leg : Legal p s A)
    (e : Q₀ (-(∑ i ∈ Z, p i)) d z y) (l : OnAxes L (rewind B₀ X z))
    (nz : vac (A.C (fixedAxes F Z * rewind B₀ X z)) ≠ 0) :
    ∃ y ∈ generatedBy Q, probe (exactForm p A) Z L y ≠ 0 := by
  refine ⟨rewind E₀ X y,?_,?_⟩
  · rw [← u.onto]
    exact Submodule.mem_map.mpr ⟨y,Submodule.subset_span ⟨_,_,_,e⟩,rfl⟩
  unfold exactForm
  rw [probe_eq (u.returns e) leg.zero_slack,l.masked,add_neg_cancel,ite_eq_left rfl]
  exact nz

end

/-! Push a fixed selected word of a tight rival back to the upper response space. -/
section

include u

theorem recover (leg : Legal p s A) (b : Restored α Ω π σ p γ ξ A A₀ Z₀ q K)
    (sep : ∀ i ∈ Z, i ∉ α.zone)
    (m : Preserves A₀ L) (h : Ω ⊆ L) (k : ∀ i ∈ Y, i ∈ L)
    (v : Pick α Y) (cost : weight (twist Z₀ π) Y = -(∑ i ∈ Z, p i))
    (nz : vac (K.C (fixedAxes F Z * term F Y.reverse)) ≠ 0) :
    ∃ y ∈ generatedBy Q, probe (exactForm p A) Z L y ≠ 0 := by
  have r : ∃ d y, Q₀ (-(∑ i ∈ Z, p i)) d (A₁ (term F Y.reverse)) y :=
    ⟨_,(u.build.reads _ _ _).mpr ⟨Y,v,cost,rfl,rfl⟩⟩
  obtain ⟨d,y,e⟩ := r
  exact response u leg e (located_test u m h k) (restored_test u b sep nz)

end

end

end

end NR53.Wedge.Spin.RangeTest
