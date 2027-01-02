import NR15.Root.HallPost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}

variable (w : Passage K B h k₀ ρ d₀ S U T Z R V e t P)
include w


theorem Passage.first_next (p : i ∈ retained T e P V)
    (a : current k₀ T e P i = .first X l f L u N) {u₀ : Flag.Note I F} (g : u₀ ∈ L) :
    ∃ j ∈ retained T e P V, i < j ∧ ∃ L' N', current k₀ T e P j = .first X l f L' u₀ N' := by
  obtain ⟨d,x⟩ := w.first_post p a
  obtain ⟨j,q,y,L',N',c⟩ := w.first _ (mem_retained.mp p).1 _ _ _ _ _ _ x _ g
  have r := d.keep (j:=j) (by rw [c,x]; rfl)
  exact ⟨_,mem_retained.mpr ⟨q,.inl r⟩,y,L',N',by rw [current_free r,c]⟩

theorem Passage.base_next (p : i ∈ retained T e P V)
    (a : current k₀ T e P i = .first X l f L u N) :
    ∃ j ∈ retained T e P V, ∃ L' u₀, current k₀ T e P j = .first X l f L' u₀ [] := by
  obtain ⟨d,x⟩ := w.first_post p a
  obtain ⟨j,q,L',u₀,c⟩ := w.base _ (mem_retained.mp p).1 _ _ _ _ _ _ x
  have r := d.keep (j:=j) (by rw [c,x]; rfl)
  exact ⟨_,mem_retained.mpr ⟨q,.inl r⟩,L',u₀,by rw [current_free r,c]⟩

theorem Passage.second_next (p : i ∈ retained T e P V)
    (a : current k₀ T e P i = .second X l m) (z : r ∈ X) (g : r ≠ l) :
    ∃ j ∈ retained T e P V, current k₀ T e P j = .second X l r ∧
      (ρ m < ρ r → i < j) ∧ (i < j → ρ m ≤ ρ r) := by
  have b := (mem_retained.mp p).1
  obtain ⟨s,u,eq,y⟩ := w.second_post p a
  have d := w.valid _ b
  obtain ⟨Q,k,n,v⟩ := Valid_second d s
  have c := w.star p s
  have o : k₀ r = l := by
    rw [← eq] at z
    exact ((c.2.2.2.1.2 _).mp z).trans ((congrArg _ u).trans y)
  have f : r ≠ k₀ r := by rwa [o]
  rw [← eq] at z
  have q := w.stock b z
  have t := (w.route.in_carry d.closed q f).mp z
  have rn := (w.route.out _ q f).2
  rw [v,area] at t
  rw [v] at d
  rw [(d.1.2 _).mp t] at rn
  obtain ⟨j,h,mj,ge,le⟩ := w.second _ b _ _ _ v _ t rn
  have a₁ : out e j = r := by rw [out,mj]; rfl
  have a₂ : (e j).tier ≠ true := by rw [mj]; exact Bool.false_ne_true
  have a₃ : j ∈ retained T e P V := mem_retained.mpr ⟨h,.inr ⟨a₂,a₁.symm ▸ q⟩⟩
  rw [out,v,pin] at u
  subst n
  refine ⟨_,a₃,?_,ge,le⟩
  rw [w.swap_star a₃ a₂,a₁,o,←eq,reserve,reserve,mj,v]
  rfl

end NR15.Root.Hall
