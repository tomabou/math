import NR15.Flag.WharfDom
import NR15.Flag.ShelfSource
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
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


open NR15.Flag.Aux.Wharf
variable {p₀ : Route} {r₀ : ℕ}
    (shape : Spec (((M,a.val),n,U₀),p₀) C name b r₀)
    (low : n ≤ beginAt p₀)
local notation "boat₀" => (Prod.mk D₁ p₀)
local notation "row₀" => (cargo boat₀)
local notation "at₀" => (addr boat₀ C Bottom.name)

include r c
theorem at_row (l : ↥(TF.Children z k)) :
    Deck.row row₀ (name l) = item boat₀ (name l) := by
  apply Aux.Wharf.row
  change name l ∈ DNS.RangeCheck.support (Fold.children (Fold.Panel.lists M a.val))
  rw [(listed r c).1]
  exact mem_image_of_mem _ (mem_univ _)

include shape low mounted
theorem at_tag (l : ↥(TF.Children z k)) :
    Bundle.Resides (C l) (Deck.row row₀ (name l)).2 Fin.val Z (beginAt p₀)
      (amount r a z k W l) := by
  rw [at_row r c]
  exact shape.stores (fun i => (mounted i).stores) low l

include light
theorem at_deck :
    Deck.Source C (TF.colorAt z k) (TF.feeAt z k) name at₀ row₀ := by
  refine ⟨distinguish,listed r c,shape.distinct,?_,?_,?_,?_,?_⟩
  · intro l
    rw [at_row r c]
    rfl
  · intro l
    rw [at_row r c]
    change decide ((tip l).val < Level.count (Fold.Panel.cabinet M)) = decide (s (tip l) = 1)
    rw [r.same,Fold.thin_count,light (tip l)]
    cases u : decide ((tip l).val < Level.count x) <;> simp [TF.tone]
  · intro l
    rw [at_row r c]
    change Slice.wage (Fold.Panel.cabinet M) (depth (b₁)+1) (tip l).val = _
    rw [r.same,Fold.thin_wage,depth_at r c]
    exact c.u.outer.price (c.u.enters c.room l).1 r.sums r.sound.own
  · intro l; exact (at_tag r c mounted shape low l).toStores
  intro l j;rw [at_row r c]
  exact get_arm (u:=boat₀) (v:=name) (d:=C) (fun i => (mounted i).stores) j

end Bottom
end NR15.Flag.Ordered
