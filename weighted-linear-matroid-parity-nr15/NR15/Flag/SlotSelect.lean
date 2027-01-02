import NR15.Flag.SlotPlace

/-! Read and certify the selected child. -/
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

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}


local notation "b₁" => (Prod.mk M (Fin.val a))

include r c


theorem enough : 0 < (options (b₁)).1 := by
  obtain ⟨b,i,⟨g,t⟩,e⟩ := c.choice
  have h := (mem_filter.mp ((c.cell b).mpr g)).1
  obtain ⟨j,m,w⟩ := DNS.Stack.Lists.exists (r.more a).core (mem_image_of_mem _ h)
  obtain ⟨k,y,_⟩ := (enumerate_spec (usable (b₁)) (Fold.core (lists (b₁))).1).all j m
    ((valid r c b i j g w).mpr ⟨e,t⟩)
  exact (Nat.zero_le _).trans_lt y

theorem basic : ∃ b : ↥(TF.Children z k),
    Viable z k b ∧ first (b₁) = (z.hubs.hub b.val).val := by
  have t := (enumerate_spec (usable (b₁)) (Fold.core (lists (b₁))).1).valid 0 (enough r c)
  obtain ⟨i,m,h⟩ := mem_image.mp (DNS.Stack.Lists.get (r.more a).core t.1)
  obtain ⟨b,n⟩ := c.cover _ (c.site.mp m)
  have y := (valid r c b i _ n h.symm).mp t.2
  refine ⟨b,⟨i,⟨n,y.2⟩,y.1⟩,?_⟩
  exact (congrArg (owner (b₁)) h.symm).trans (owner_at r c n)

theorem selected : ∃ b : ↥(TF.Children z k),
    Best r.sound a z k b ∧ select (b₁) = (z.hubs.hub b.val).val := by
  unfold select
  by_cases h : ∃ a', Fold.Heavy r.sound a a'
  · obtain ⟨a',z₀⟩ := h
    obtain ⟨b,u⟩ := c.splits z₀.1
    refine ⟨b,⟨thick (c.large z₀.1 u),fun r w => by rw [Fold.heavy_unique w z₀,u]⟩,?_⟩
    have y : head (b₁) = a'.val+1 := (r.valid.heavy _ _).mpr z₀
    rw [y,ite_eq_right (by omega : a'.val+1 ≠ 0),Nat.add_sub_cancel,← u]
    change Fold.headAt (Fold.Panel.directory M).1 a'.val = _
    rw [r.valid.dir]; rfl
  obtain ⟨b,y,e⟩ := basic r c
  have w : head (b₁) = 0 := (r.valid.endPath _).mpr h
  exact ⟨b,⟨y,fun _ m => (h ⟨_,m⟩).elim⟩,(ite_eq_left w).trans e⟩

end Bottom
end NR15.Flag.Ordered

