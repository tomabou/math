import NR15.Flag.EntryClose
import NR15.Flag.PipeCompact

/-! Index a level chronologically. The equivalence is a logical
view of the list already in the physical directory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}


structure Schedule (b₀ : Level.Sound N x) (M : Fold.Panel F) (ℓ : ℕ)
    (e : Fin L ≃ Fold.Bucket b₀ ℓ) : Prop where
  length : (Fold.Panel.order M ℓ).1 = L
  slot : ∀ i : Fin L, (Fold.Panel.order M ℓ).2 i.val = (e i).val.val
  prior : ∀ i j, Heavy b₀ (e i).val (e j).val → i.val = j.val+1

def entered (e : Fin L ≃ Fold.Bucket b₀ ℓ) (t : ℕ) (a : Fold.Slot x) :=
  lev b₀ a < ℓ ∨ ∃ i : Fin L, i.val < t ∧ (e i).val = a

def address (N n t : ℕ) := n + (4*N+4)*t

theorem address_mono (h : t ≤ j₀) : address N n t ≤ address N n j₀ :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem address_step : address N n (t+1) = advance N (address N n t) := by
  unfold address advance; rw [Nat.mul_succ]; omega

theorem scheduled (r : Profile M x τ f) (ℓ : ℕ) :
    ∃ e : Fin (Fold.Panel.order M ℓ).1 ≃ Fold.Bucket r.sound ℓ, Schedule r.sound M ℓ e := by
  obtain ⟨e,g,p⟩ := r.packed ℓ
  exact ⟨e,rfl,g,p⟩

theorem entered_mono (h : entered e t a) (b : t ≤ j₀) : entered e j₀ a :=
  h.imp_right fun ⟨i,m,y⟩ => ⟨i,m.trans_le b,y⟩

theorem new_slot (e : Fin L ≃ Fold.Bucket b₀ ℓ) (i : Fin L) :
    ¬entered e i.val (e i).val := by
  rintro (h|⟨j,b,p⟩)
  · exact h.ne (e i).property
  exact b.ne (congrArg Fin.val (e.injective (Subtype.ext p)))

theorem next_slot (h : entered e (i₀.val+1) a) : a = (e i₀).val ∨ entered e i₀.val a := by
  rcases h with y|⟨j,m,rfl⟩
  · exact .inr (.inl y)
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ m) with b|l
  · rw [show j=i₀ from Fin.ext b];exact .inl rfl
  exact .inr (.inr ⟨_,l,rfl⟩)

variable (z₀ : Schedule b₀ M ℓ e)
include z₀

theorem heavy_time (h : Heavy b₀ (e i₀).val a) :
    ∃ j : Fin L, j.val+1=i₀.val ∧ (e j).val = a := by
  obtain ⟨j,q⟩ := e.surjective ⟨a,h.2.symm.trans (e i₀).property⟩
  have y := congrArg Subtype.val q
  change (e j).val = a at y
  exact ⟨j,(z₀.prior _ _ (y.symm ▸ h)).symm,y⟩

theorem earlier_child (h : Child b₀ (e i₀).val a) :
    entered e i₀.val a := by
  have y : lev b₀ a ≤ lev b₀ (e i₀).val := Nat.log_mono_right (card_le_card h.sub)
  rcases lt_or_eq_of_le y with b|b
  · exact .inl (b.trans_eq (e i₀).property)
  obtain ⟨j,t,u⟩ := heavy_time z₀ (i₀:=i₀) ⟨h,b.symm⟩
  exact .inr ⟨j,by omega,u⟩

end Pass
end Bottom
end NR15.Flag.Ordered
