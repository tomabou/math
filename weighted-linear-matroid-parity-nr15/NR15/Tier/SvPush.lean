import NR15.Tier.SvSum
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

variable {Y : Set I} {g : Spin B} {g' : Spin E}

theorem divide_other (b : Built r₀ α π s t P₀ B) (h : Paired Y α)
    (m : Divides Y α.zone) (a : I) :
    ∃ i ∈ α.zone, ∃ j ∈ α.zone, i ≠ j ∧ i ≠ a ∧ j ≠ a := by
  obtain ⟨⟨i,e,j,f,g⟩,⟨k,o,l,p,r⟩⟩ := divide_axes b h m
  by_cases z : a ∈ Y
  · exact ⟨k,o.1,l,p.1,r,fun u => o.2 (u.symm ▸ z),fun u => p.2 (u.symm ▸ z)⟩
  exact ⟨i,e.1,j,f.1,g,fun u => z (u ▸ e.2),fun u => z (u ▸ f.2)⟩

theorem Guard.high (n : Guard N x) (e : v a = 1) (A : Form F V) (s : I → ℤ) :
    Guard (tip a (Radius.shift ((bright_spin s A e).chain (flipped a)) N))
      (peak s A a v x) := by
  have h := ((n.shift ((bright_spin s A e).chain (flipped a))).gen).shift (flipped a)
  change Guard _ ((flip F a) (Wedge.gen F (firstVec ((flip F a) (bright s A a v e x))))) at h
  rw [← focus_flip,flip_twice] at h
  exact h

theorem Local.high (h : Local N L) (e : v a = 1) (s : I → ℤ) (m : a ∈ L)
    (z : ∀ i ∉ L, A.val (axis F i) = 0) (u : ∀ i ∉ L, v i = 0) :
    Local (shift ((bright_spin s A e).chain (flipped a)) N) L := by
  rw [shift_chain (bright_spin s A e) (flipped a)]
  exact (h.conj (Interior.bright s e m z u).slice).conj (Slice.flip m)

theorem Spur.high (e : v a = 1) (s : I → ℤ) (A : Form F V)
    (k : Project ((bright_spin s A e).chain (flipped a)) L S a)
    (w : lower (shift ((bright_spin s A e).chain (flipped a)) N) ≠ 0)
    (h : Local (shift ((bright_spin s A e).chain (flipped a)) N) L)
    (m : ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ i ≠ a ∧ j ≠ a) :
    Mark (tip a (shift ((bright_spin s A e).chain (flipped a)) N)) L ((peak s A a v) '' S) := by
  obtain ⟨i,x,j,y,o,d,f⟩ := m
  refine ⟨tip_hit w a,tip_nil _ _,?_⟩
  have r : Spread L ((flip F a) '' ((bright s A a v e) '' S)) := by
    rw [Set.image_image]
    exact k.1
  have t := spur_tip r h w x y o d f
  rw [Set.image_image] at t
  exact t

theorem Interior.extend (u : Interior g L) (h : Interior g' L) :
    Interior (g.chain g') L := by
  simpa only [Set.union_self] using u.join h

end NR15.Radius
