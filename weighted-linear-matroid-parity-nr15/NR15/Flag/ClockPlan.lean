import NR15.Flag.ClockCells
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
local notation "boat₀" => (Prod.mk D₁ p₀)
local notation "row₀" => (cargo boat₀)
local notation "at₀" => (addr boat₀ C Bottom.name)

open Aux
variable {t₀ : Fold.Slot x → ℕ} {d₀ : ℕ} {l' : ↥(TF.Children z k)}
   (clock : Ridge.Clock r.sound t₀ d₀)
   (dims : N ≤ Aux.Wharf.N p₀)
   (bound : ∀ i : Fin N, Epoch.raw p₀.1 i.val < 3*Aux.Wharf.N p₀)
   (injective : Function.Injective (fun i : Fin N => Epoch.raw p₀.1 i.val))
   (prior₀ : ∀ q, Fold.Child r.sound a q →
      Crossing.support (U₀ q.val).1 false ⊆ Ridge.keepers (Aux.Wharf.N p₀) r.sound t₀ q)
local notation "live₀" => (Aux.Wharf.live boat₀)
local notation "K₀" => (Aux.Wharf.N p₀)
local notation "bin₀" => (Ridge.keepers K₀ (Profile.sound r) t₀)

include r c mounted prior₀ bound best dims
theorem side_off (e : l ≠ b) (i : Fin (C l).n) :
    live₀ (name l) i.val ∉ Zone.arms K₀ (Ridge.rank r.sound a) := by
  rcases live_origin r c mounted prior₀ l i with v|⟨q,h,t,g⟩
  · rw [v]; apply Zone.raw; have := bound (θ₀ l (some i)); unfold Zone.span;omega
  have f : Ridge.rank r.sound a ≠ Ridge.rank r.sound q :=
    fun w => e (distinguish (congrArg Fin.val
      (t.symm.trans (best.2 q (Ridge.same_child ⟨h,w⟩)))))
  exact fun p => Set.disjoint_left.mp (Zone.apart (Ridge.rank_small dims _ _)
    (Ridge.rank_small dims _ _) f) p (Ridge.keeper g)

include light clock injective
theorem certified
    (chosen : center p₀ = name b)
    (birth : Aux.Wharf.base p₀ = Ridge.address K₀ r.sound t₀ a)
    (low : Aux.Wharf.last p₀ < Aux.Wharf.base p₀)
    (absent : Aux.Wharf.last p₀ ≠ 0 → ¬Zone.Quiet K₀ (Aux.Wharf.last p₀))
    (pr : Aux.Wharf.last p₀ ≠ 0 → 0 < Ridge.pos r.sound a) :
    Spec boat₀ C name b (Ridge.rank r.sound a) := by
  have q (i) (j : Fin (C i).n) := live_row (p₀:=p₀) r c mounted clock dims bound prior₀ j
  refine ⟨chosen,distinguish,⟨_,birth⟩,low,absent,fun i => bound (tip i),?_,?_,?_,
    live_unique r light c mounted clock dims bound injective prior₀,
    fun i j => (q i j).1,?_,
    fun i e j => side_off r c mounted best dims bound prior₀ e j⟩
  · intro i l e
    exact distinguish (congrArg Fin.val
      (show tip i = tip l from injective e))
  · have v : Function.Injective (fun j : Fin (C b).n => θ₀ b (some j)) :=
      fun _ _ e => Option.some.inj ((mounted b).pos.inj e)
    have g := Fintype.card_le_of_injective _ v
    rw [Fintype.card_fin,Fintype.card_fin] at g
    exact g.trans dims
  · intro i j
    exact (q i j).2.trans_eq birth.symm
  intro w i
  obtain ⟨a',l⟩ := Ridge.line.exists_iff.mpr (pr w)
  have v : Fold.hub r.sound a' = tip b := best.2 _ (Ridge.same_child l)
  have y := live_used (p₀:=p₀) r c mounted prior₀ l.1 v i
  change _ ∈ Zone.arms K₀ (Ridge.rank r.sound a)
  rw [l.2]
  exact Ridge.keeper y

end Bottom
end NR15.Flag.Ordered
