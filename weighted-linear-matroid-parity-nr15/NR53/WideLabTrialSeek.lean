import NR53.WideLabTrialProbe
import NR53.CollectWalk

/-! The preexisting column product is confined to roots completely outside the unread region. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
variable {κ : Archive F (Fin n)} {o : ℕ}

def Earlier (κ : Archive F (Fin n)) (o : ℕ) (L : Set (Fin n)) :=
  ∃ (M : Set (Fin n)) (U : Op), Spin U ∧ Confined U M ∧ Disjoint M L ∧ κ.Shows o U

theorem Earlier.shrink (r : Earlier κ o L) (sub : G ⊆ L) : Earlier κ o G := by
  obtain ⟨m,u,s,c,h,g⟩ := r
  exact ⟨m,u,s,c,h.mono_right sub,g⟩

theorem Earlier.next
    (r : Earlier (Branched.orderTag n b₂) b₀.1 (L ∪ G))
    (f : Journal root a π p s L P A u b₀ b₁)
    (w : Prefix b₁ b₂) (d : Disjoint L G) :
    Earlier (Branched.orderTag n b₂) b₁.1 G := by
  obtain ⟨_,α,Q,U,x,rfl,_,_,k,_,_⟩ := f
  obtain ⟨M,Y,t,c,h,g⟩ := r
  have a := k _ w
  have b := a.clean.built
  have v := a.observe (fun _ _ => ⟨rfl,rfl⟩)
    (Dₐ:=physical (form U)) (fun _ _ _ => rfl)
    t c (h.mono_right Set.subset_union_left) g
  exact ⟨_,_,t.chain b.operator,c.join b.confined,
    Set.disjoint_union_left.mpr ⟨h.mono_right Set.subset_union_right,d⟩,x ▸ v.2⟩

end NR53.Phys.Reader.Collect
