import NR15.Flag.BrineArrived

/-! The private pin of a pale stage precedes the packet in the same slot.
Filtering uses only inequality between their addresses. -/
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

namespace Pale
variable {a : Fold.Slot x} {b₀ : Level.Sound N x} {I : Ids}
  (u : Release x A τ f pay y g T z q)
  (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
  {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)
  [Fintype U]
  {e : ↥(TF.Children z k) → Ledger F N (Fin m)}
  {d₀ : Ledger F N (Fin m)}


variable {V : Batch.Input F} {src : ℕ → Fin m} {n : ℕ}
  (little : ∀ l : ↥(TF.Children z k), l ≠ b →
      Dyad M x s (g+1) (z.hubs.hub l.val) (e l))


namespace Slip


open Bundle NR15.Flag.Numerical

variable {X : ArrayIn F}
  (st : Bundle.Stores d₀ X.2.1.1)
  (base : ∀ i : Fin d₀.n, Bundle.name X.2.1.1 i.val ≠ X.2.1.2)
  {l : Fin d₀.n} (dark : d₀.tint l = 1)
  {j₀ k₀ : ℕ}


include st base in
theorem at_pos_apart (j₀ k₀ : ℕ) (b : k₀ < (align X).2.1.1.1)
    (m : dest (align X,j₀) k₀ = name X.2.1.1 l.val) :
    pos (align X,j₀) k₀ = l.val := by
  have z : (Counter.active X.2.1).2 k₀ < Counter.width X.2.1 := by
    apply Counter.inside
    rw [← (Counter.names X.2.1).1]
    exact mem_image.mpr ⟨k₀,mem_range.mpr b,rfl⟩
  let a := (Counter.active X.2.1).2 k₀
  change Counter.addr X.2.1 a = _ at m
  rw [Counter.addr] at m
  split at m
  · exact ((base l) m.symm).elim
  next e =>
    apply st.unique _ _ m
    · apply mem_range.mpr
      change Bundle.count X.2.1.1 - a < Bundle.count X.2.1.1
      change a < Counter.width X.2.1 at z
      rw [Counter.width] at z; omega
    rw [st.len]; exact mem_range.mpr l.isLt

include st base dark in
theorem exact_at_apart (h : j₀ < total X.1) :
    response (project X) j₀ (slotOf d₀ X.2.1 (some l)) =
    if j₀%3 = 0 then 0 else
      if d₀.price l + low X.1 - wage X.1 (step X.1 (j₀/3)) (head X.1) +
          pairPrice X.1 j₀ = 0 then X.2.2.1 (side X.1 j₀) (name X.2.1.1 l.val) else 0 := by
  have a : place d₀.n (some l) ∈ Counter.slots X.2.1 := by
    rw [Counter.listed st]
    exact Counter.accept _ (.inr dark)
  obtain ⟨z,b,n⟩ := mem_image.mp (Counter.present a)
  let A := (align X,j₀)
  have m : dest A z = name X.2.1.1 l.val := by
    change Counter.addr X.2.1 ((Counter.active X.2.1).2 z) = _
    rw [n]; exact nonpivot st _
  have y : z < A.1.2.1.1.1 := mem_range.mp b
  have t := at_pos_apart st base j₀ z y m
  rw [nonpivot st,response]
  change store (contacts (align X) j₀) X.2.1.2 _ _ = _
  rw [store_other _ _ (base l),contacts,tab_in _ _ (show j₀ < total (align X).1.1 from h)]
  have q : filtered A (name X.2.1.1 l.val) = value A z := by
    rw [← m]
    apply scatter_on y
    intro k hk r
    have d := at_pos_apart st base j₀ k hk (r.symm.trans m)
    change pos A k = l.val at d
    change pos A z = l.val at t
    rw [value,value,r,d,t]
  change pos A z = l.val at t
  rw [q,value,m,t,st.price]
  rfl


variable {V₀ : Type} [AddCommGroup V₀] [Module F V₀]
    {E : ℕ → (Fin N → F) →ₗ[F] V₀}
    {B : Wedge.Form F V₀}
    {W : Fin d₀.n → V₀}


section
variable (known : Knows B E d₀ W X)
    (ticket : X.1 = (clear M,a.val,I))
    (a₀ : Layout r.sound a I)

include st base known in
theorem measure_apart (h : j₀ < X.1.2.2.1) :
    Measured B d₀ (low X.1) (prices X.1 j₀).1 W X.2.1 (item (project X) j₀).1
      (E (step X.1 j₀) (Batch.axisAt F N (left X.1 j₀)))
      (E (step X.1 j₀) (Batch.axisAt F N (right X.1 j₀)))
      (prices X.1 j₀).2.1 (prices X.1 j₀).2.2 := by
  constructor
  intro j b
  have v : 3*j₀+2 < total X.1 := by unfold total;omega
  have c := exact_at_apart st base b (show 3*j₀ < total X.1 by omega)
  have z := exact_at_apart st base b (show 3*j₀+1 < total X.1 by omega)
  have k := exact_at_apart st base b v
  simp only [show 3*j₀%3=0 by omega,if_true] at c
  simp only [pairPrice,side,show (3*j₀+1)%3=1 by omega,
    show (3*j₀+1)/3=j₀ by omega,if_true,Nat.one_ne_zero,if_false,
    known _ h j b _ (.inl rfl)] at z
  simp only [pairPrice,side,show (3*j₀+2)%3=2 by omega,
    show (3*j₀+2)/3=j₀ by omega,show (2:ℕ) ≠ 1 by decide,
    show (2:ℕ) ≠ 0 by decide,if_false,known _ h j b _ (.inr rfl)] at k
  exact ⟨c,z,k⟩

include r st base known ticket a₀ in
theorem sent_apart : Sent x r.sound a I B E d₀ W (draft X) := by
  intro j i w
  have m : j.val < X.1.2.2.1 := by rw [ticket]; exact j.isLt
  have y := measure_apart st base known m
  have k : step X.1 j.val = Fold.gate r.sound a i := by
    rw [ticket]
    exact (pair (X:=((M,a.val,I),X.2)) r rfl j i w a₀).2.2.2
  rw [k] at y
  rw [draft,row (X:=project X) m]
  exact y


end
variable (ticket : X.1 = (clear M,a.val,I))
    (a₀ : Layout r.sound a I)
    (h₀ : AtCell x y s (Fold.bot a) (Fold.hub r.sound a) d₀)
    (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)
    (calendar : Begins x A τ f pay s y 0)
    (grows : Growing N x 0)

variable {Y₁ : Fin N → Fin N → F}
    (base₀ : Physical x s (Fold.bot a) (Fold.hub r.sound a) Y₁)
    {U₀ : Fin d₀.n → Fin N → F}
    (under : Under x (Fold.bot a) (Fold.hub r.sound a) s d₀ U₀)
    (walk : Walk x A τ f pay s y B E)
    (known : Knows B E d₀ (E (Fold.top a) ∘ Flood.oldArm r.sound a Y₁ d₀ U₀) X)

include r ticket a₀ st h₀ white base₀ base binary grows calendar under walk known
theorem flood_accept_apart :
    ∃ (D : Ledger F N (Fin m)) (src : ℕ → Fin m)
      (shape : Batch.Shape d₀ D (draft X) src),
      Roll M x A τ f pay s y (Fold.hub r.sound a) (Fold.bot a) d₀ (Fold.top a) D ∧
      Under x (Fold.top a) (Fold.hub r.sound a) s D (Flood.fore r.sound a Y₁ U₀ shape) ∧
      Filled M r.sound a I (draft X) src ∧
      ∀ i < Batch.pairs (draft X), (Batch.row (draft X) i).2.1.2.2 = (src i).val := by
  have y := present r calendar grows (Fold.wide le_rfl (Fold.depth r.sound a))
    (Fold.in_body.mp (Fold.home r.sound _))
  let b : Fin m := ⟨_,y⟩
  let e := fun j => Fold.Panel.serial M (I.2 j)
  let src := fun j => if w : e j < m then (⟨_,w⟩ : Fin m) else b
  have c : Filled M r.sound a I (draft X) src := draft_filled r ticket a₀
    (fun j w => by rw [show src j = ⟨_,w⟩ from dite_eq_left w])
  have g := sent_apart r st base known ticket a₀
  have t := Flood.projected r.sound.own r.sums walk base₀ under h₀
  rw [← c.base] at t
  obtain ⟨D,p,w⟩ := realizeBatch r a₀ c h₀ st white binary g walk t
  exact ⟨D,src,w,p,Flood.remains r.sound.own r.sums walk base₀ under h₀ w
    c.base c.finish (p.check h₀),c,entries r a₀ c calendar grows⟩


end Slip
end Pale
end NR15.Flag.Ordered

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

namespace Pale
variable {a : Fold.Slot x} {b₀ : Level.Sound N x} {I : Ids}
  (u : Release x A τ f pay y g T z q)
  (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
  {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)
  [Fintype U]
  {e : ↥(TF.Children z k) → Ledger F N (Fin m)}
  {d₀ : Ledger F N (Fin m)}



variable (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)

open Aux Bundle
variable {B₀ : Wedge.Form F (Fin N → F)} {E₀ : Pullback F N}
    {W : Fin N → Fin N → F} {C : Fin d₀.n → Fin N → F}
    {D₀ : Brine.Request F} {P₀ Q₁ : Mix.Reg F N}
    (ticket : D₀.1.1 = (Slip.clear M,a.val,I))
    (plan : Layout r.sound a I)
    (pass : Pale.Walk x A τ f pay s y B₀ E₀)
    (v : Under x (Fold.bot a) (Fold.hub r.sound a) s d₀ C)
    (ws : Physical x s (Fold.bot a) (Fold.hub r.sound a) W)
    (sheet : Mix.Covers B₀.val P₀ Q₁ D₀.2.2.1)
    (read : ∀ i ∈ Fold.Body r.sound a \ Fold.Core r.sound a,
      P₀ false (D₀.2.1 i.val) (E₀ (Fold.gate r.sound a i) (axis F i)))
    (src₀ : Stores d₀ D₀.1.2.1.1)
    (columns : ∀ i, d₀.tint i = 1 → Q₁ true (Bundle.name D₀.1.2.1.1 i.val) (E₀ (Fold.bot a) (C i)))
    (tip : s (Fold.hub r.sound a) = 1 → Q₁ true (D₀.2.1 (Fold.hub r.sound a).val)
      (E₀ (Fold.bot a) (W (Fold.hub r.sound a))))
    (prices : ∀ i : Fin d₀.n, D₀.2.2.2 (Bundle.name D₀.1.2.1.1 i.val) =
      probe x (Fold.top a) (Fold.bot a) (Fold.hub r.sound a) (C i))
local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub (Profile.sound r) a)
local notation "adjust₀" => (Flood.oldArm (Profile.sound r) a W d₀ C)
local notation "base₀" => (Brine.input D₀)

local notation "X₁" => (Brine.job D₀)
local notation "V₁" => (Slip.draft X₁)
local notation "new₀" => (Batch.run V₁)
variable {K₀ : ℕ}
    (old : Bundle.Resides d₀ D₀.1.2.1.1 Fin.val D₀.1.2.2.2.2 D₀.1.2.2.2.1 K₀)
    (cell : AtCell x y s (Fold.bot a) (Fold.hub r.sound a) d₀)
    (white : ∀ i : Fin N, Level.count x ≤ i.val → s i = -1)
    (binary : ∀ i, s i = 1 ∨ s i = -1)
    (pin : ∀ i : Fin d₀.n, Bundle.name D₀.1.2.1.1 i.val ≠ D₀.1.2.1.2)
    (leaf : ∀ i < m, TagTree.Valid D₀.1.2.2.2.2 D₀.1.2.2.2.1 i {i} 2)

include r ticket plan calendar grows pass sheet read old columns tip prices ws v
  cell white binary pin leaf

theorem white_arrived_apart :
    ∃ (D : Ledger F N (Fin m)) (src : ℕ → Fin m)
      (shape : Batch.Shape d₀ D V₁ src),
      Roll M x A τ f pay s y hub₀ bot₀ d₀ top₀ D ∧
      Under x top₀ hub₀ s D (Flood.fore r.sound a W C shape) ∧
      Filled M r.sound a I V₁ src ∧
      Bundle.Resides D new₀.1.1 Fin.val new₀.1.2 (Batch.base V₁+Batch.width V₁) (K₀+4) := by
  have u := input_knows r calendar grows ticket plan pass v ws sheet read old.toStores
    columns tip prices
  obtain ⟨D,src,h,z,p,a₀,n⟩ := Slip.flood_accept_apart (X:=X₁) r old.toStores pin
    ticket plan cell white binary calendar grows ws v pass u
  refine ⟨D,src,h,z,p,a₀,?_⟩
  exact Batch.resides (x:=V₁) (src:=src) old h (fun i _ => leaf _ (src i).isLt) n

end Pale
end NR15.Flag.Ordered

