import NR15.Flag.PierLibrary
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Ordered.Bottom.Pass.Pier
open NR53 NR53.Phys NR53.Phys.Bands NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front NR53.Skew NR53.Skew.Hubs NR53.Packing Finset Matrix Module
open NR15.Root.Tags NR15.Tier.Tree NR15.Run NR15.Tier NR15.Root
open Numerical Course Sight Summit NR53.Branched Harbor NR15.Flag.Aux
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m : ℕ}
  {z₀ : NR53.Branched.Depot F} {M : Fold.Panel F} {y : Publication F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
  {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M (Branched.start z₀ 0) τ f)
  {ψ : BasisAt F N}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {W : Shelf}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
  {f₀ : Fin N → Prop} (stack : Stacked R (Branched.start z₀ 0) P)
  [Fintype U] [Fintype H] [DecidableEq H]
  [Fintype (Pillar R f₀)]
  (q : Calendar A τ f pay (Front.paint N (Branched.start z₀ 0).1.1) R (evalAt N (Branched.start z₀ 0).1.1.1.2) (piles N (Branched.start z₀ 0)) P (others R f₀) Q)
  (safe : Safe Q (others R f₀))
  (eq : ∀ i, y 0 i = Q (R.ofAxis i))
  {d : Pillar R f₀ → Ledger F N (Fin m)} {θ : ∀ l, (d l).Slot → Fin N}
  (g : ∀ l, Vault.Registered (Branched.start z₀ 0) y (Front.paint N (Branched.start z₀ 0).1.1) M (state M W false) ψ (R.hub l.val) (d l) (θ l))
local notation "v₁" => Summit.load M (state M W false) N (Level.count (Branched.start z₀ 0))
local notation "s₁" => Front.paint N (Prod.fst (Prod.fst (Branched.start z₀ 0)))
variable {B : Pillar R f₀ → Prop} {U₀ : Mem Bool}
local notation "X₁" => Branched.start z₀ 0
local notation "p₁" => (((v₁),U₀) : Harbor.Dock F)
local notation "c₁" => Atlas.chosen ψ U₀
local notation "m₁" => (view (p₁))


variable {ξ : Mem ℕ} {E : (Fin N → F) →ₗ[F] (Fin N → F)} {Y : Mix.Reg F N}
    (z : Library r.sound y (Front.paint N (Branched.start z₀ 0).1.1) M W E Y ξ)
    (b : ∀ l, Delivered (Branched.start z₀ 0) (Front.paint N (Branched.start z₀ 0).1.1)
      M W E Y ξ (R.hub l.val) (d l) (θ l))
    (w : Mask B U₀)
local notation "u₁" => showAt (p₁)

def name (M : Fold.Panel F) (W : Shelf) (ξ : Mem ℕ) (U₀ : Mem Bool) (i : ℕ) :=
  if U₀ i then address M W ξ i else ξ i

include r z stack q safe eq in
theorem common : ∃ d : Pillar R f₀ → Ledger F N (Fin m), ∃ (θ : ∀ l, (d l).Slot → Fin N)
    (ψ : BasisAt F N),
    (∀ l, Vault.Registered (X₁) y (s₁) M (state M W false) ψ
      (R.hub l.val) (d l) (θ l)) ∧
    ∀ l, Delivered (X₁) (s₁) M W E Y ξ (R.hub l.val) (d l) (θ l) := by
  have light := paint_ok (X₁) N
  choose d θ a h v using fun l : Pillar R f₀ => issued r z light stack q safe eq l.val l.property
  let ψ := fun i : Fin N => if u : R.ofAxis i ∈ others R f₀ then a ⟨_,u⟩ i else axis F i
  refine ⟨d,θ,ψ,?_,v⟩
  intro l
  refine {h l with column := ?_}
  intro i
  have o : R.ofAxis (θ l i) = l.val := by
    have t := (Slice.start stack).cell (R.own l.val) (Nat.zero_le _)
    exact show θ l i ∈ grove R l.val by rw [t]; exact (h l).inside i
  have y : R.ofAxis (θ l i) ∈ others R f₀ := o.symm ▸ l.property
  rw [show ψ (θ l i) = a ⟨_,y⟩ (θ l i) from dite_eq_left y,
    (show (⟨_,y⟩ : Pillar R f₀) = l from Subtype.ext o)]
  exact (h l).column i

include r z stack q eq g b w
theorem supported (i : Fin N) :
    ∃ X, X ∈ zone F (grove R (R.ofAxis i)) ∧
      Shadow.Below (evalAt N z₀.1.1.2) (Mixed.price (u₁) i.val) X ((c₁) i) ∧
      ∀ c, c = false ∨ i.val < Level.count (X₁) → Y c (name M W ξ U₀ i.val) (E X) := by
  have t : wageOn N (X₁) 0 = evalAt N z₀.1.1.2 := funext (Vault.root_wage _)
  have tone (i : Fin N) (h : i.val < Level.count (X₁)) : (s₁) i = 1 :=
    by rw [paint_ok _ _,decide_eq_true h];rfl
  by_cases v : Mixed.Raw B i
  · have o := (Slice.start stack).cell (R.own (R.ofAxis i)) (Nat.zero_le _)
    obtain ⟨X,u,k⟩ := z.rows (R.hub (R.ofAxis i)) i (by
      rw [← o];exact rfl)
    obtain ⟨a,_,f⟩ := Harbor.inactive (ψ:=ψ) (z:=state M W false) r w i v
    rw [a,f]
    refine ⟨X,zone_iff.mpr (fun j h => ?_),?_,?_⟩
    · rw [o];exact u.inside j h
    · have h := u.grade
      rw [t] at h
      exact h
    intro c h
    rw [name,(w i).mpr v]
    exact k c (h.imp_right (tone i))
  unfold Mixed.Raw at v
  push Not at v
  obtain ⟨l,h,o,u⟩ := v
  obtain ⟨j,rfl⟩ := Harbor.cover r stack q eq g l i o u
  obtain ⟨X,low,k⟩ := b l
  rw [(Harbor.active stack g w l h j).2.1,Harbor.row stack g w l h j,o]
  refine ⟨X j,zone_iff.mpr (fun p v => ?_),?_,?_⟩
  · rw [(Slice.start stack).cell (R.own l.val) (Nat.zero_le _)]
    exact low.loc j p v
  · have y := low.price j
    rw [t] at y
    exact y
  intro c v
  rw [name,ite_eq_left (Harbor.switched stack g w l h j)]
  apply k j c
  exact v.imp_right fun p => (g l).color j |>.trans (by unfold Harbor.align at p;rw [decide_eq_true p]; rfl)

end NR15.Flag.Ordered.Bottom.Pass.Pier

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Ordered.Bottom.Pass.Pier
open NR53 NR53.Phys NR53.Phys.Bands NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front NR53.Skew NR53.Skew.Hubs NR53.Packing Finset Matrix Module
open NR15.Root.Tags NR15.Tier.Tree NR15.Run NR15.Tier NR15.Root
open Numerical Course Sight Summit NR53.Branched Harbor NR15.Flag.Aux
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N m : ℕ}
  {z₀ : NR53.Branched.Depot F} {M : Fold.Panel F} {y : Publication F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
  {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M (Branched.start z₀ 0) τ f)
  {ψ : BasisAt F N}
  {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
  {δ : ℝ} (pos : 0 < δ) {W : Shelf}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)} {Q : H → Tagged F (Fin N) (Fin m)}
  {f₀ : Fin N → Prop} (stack : Stacked R (Branched.start z₀ 0) P)
  [Fintype U] [Fintype H] [DecidableEq H]
  [Fintype (Pillar R f₀)]
  (q : Calendar A τ f pay (Front.paint N (Branched.start z₀ 0).1.1) R (evalAt N (Branched.start z₀ 0).1.1.1.2) (piles N (Branched.start z₀ 0)) P (others R f₀) Q)
  (safe : Safe Q (others R f₀))
  (eq : ∀ i, y 0 i = Q (R.ofAxis i))
  {d : Pillar R f₀ → Ledger F N (Fin m)} {θ : ∀ l, (d l).Slot → Fin N}
  (g : ∀ l, Vault.Registered (Branched.start z₀ 0) y (Front.paint N (Branched.start z₀ 0).1.1) M (state M W false) ψ (R.hub l.val) (d l) (θ l))
local notation "v₁" => Summit.load M (state M W false) N (Level.count (Branched.start z₀ 0))
local notation "s₁" => Front.paint N (Prod.fst (Prod.fst (Branched.start z₀ 0)))
variable {B : Pillar R f₀ → Prop} {U₀ : Mem Bool}
local notation "X₁" => Branched.start z₀ 0
local notation "p₁" => (((v₁),U₀) : Harbor.Dock F)
local notation "c₁" => Atlas.chosen ψ U₀
local notation "m₁" => (view (p₁))


variable {ξ : Mem ℕ} {E : (Fin N → F) →ₗ[F] (Fin N → F)} {Y : Mix.Reg F N}
    (z : Library r.sound y (Front.paint N (Branched.start z₀ 0).1.1) M W E Y ξ)
    (b : ∀ l, Delivered (Branched.start z₀ 0) (Front.paint N (Branched.start z₀ 0).1.1)
      M W E Y ξ (R.hub l.val) (d l) (θ l))
    (w : Mask B U₀)
local notation "u₁" => showAt (p₁)

def lookup (M : Fold.Panel F) (ξ : Mem ℕ) (U₀ : Mem Bool) (I : Vault.Index) (G : Grid F)
    (i j : ℕ) : F :=
  let read := fun i => if U₀ i then if (I i).1 = 0 then ξ i else (I i).2.2 else ξ i
  if Vault.boss M i = Vault.boss M j then 0 else G (read i) (read j)
def matrix (M : Fold.Panel F) (W : Shelf) (ξ : Mem ℕ) (U₀ : Mem Bool) (N R : ℕ) (G : Grid F) :=
  rectangle R N (lookup M ξ U₀ (Vault.index (led M W true)) G)
def offer (M : Fold.Panel F) (W : Shelf) (ξ : Mem ℕ) (U₀ : Mem Bool) (N R : ℕ)
    (G : Grid F) : Mixed.Display F :=
  (matrix M W ξ U₀ N R G,(showAt (Summit.load M (state M W false) N R,U₀)).2)

variable {C : Wedge.Form F (Fin N → F)} {G : Grid F}
    (rem : Shadow.Remote C E R) (v : Mix.Covers C.val Y Y G)

include r stack in
theorem boss (i j : Fin N) :
    Vault.boss M i.val = Vault.boss M j.val ↔ R.ofAxis i = R.ofAxis j := by
  have t (i : Fin N) : Vault.boss M i.val = (Wedge.home R i).val :=
    (Vault.axis_name r i).trans (stack.root.data.hub i)
  rw [t i,t j,Fin.val_inj]
  exact ⟨fun e => (R.own _).symm.trans ((congrArg R.ofAxis e).trans (R.own _)),
    congrArg R.hub⟩

include r stack q eq g z b w rem v
local notation "a₁" => offer M W ξ U₀ N (Level.count (X₁)) G

theorem first (i j : Fin N) (k : i.val < Level.count (X₁))
    (h : Mixed.price (u₁) i.val + Mixed.price (u₁) j.val = 0) :
    Mixed.row (a₁) i.val j.val = (matrixForm D.form).val ((c₁) i) ((c₁) j) := by
  obtain ⟨X,s,t,g₁⟩ := supported r stack q eq g z b w i
  obtain ⟨X',s',t',g₂⟩ := supported r stack q eq g z b w j
  refine (rectangle_in (lookup M ξ U₀ (Vault.index (led M W true)) G) k j.isLt).trans ?_
  rw [Shadow.matched (Crown.legal stack) t t' h]
  change (if Vault.boss M i.val = Vault.boss M j.val then 0
    else G (name M W ξ U₀ i.val) (name M W ξ U₀ j.val)) = _
  split
  next e =>
    have y := (boss r stack i j).mp e
    symm
    by_contra h
    obtain ⟨b,r,q⟩ := TF.supports h
    rw [← LinearMap.flip_apply] at q
    obtain ⟨a,u,m⟩ := TF.supports q
    have e : R.ofAxis a = R.ofAxis b :=
      (zone_iff.mp s a u).trans (y.trans (zone_iff.mp s' b r).symm)
    rw [LinearMap.flip_apply,matrix_at,stack.clean _ _ e] at m
    exact m rfl
  next e =>
    have y := mt (boss r stack i j).mpr e
    exact (v false _ _ (g₁ _ (.inr k)) _ _ (g₂ _ (.inl rfl))).trans
      (Shadow.on_zone rem y s s')

theorem full (i j : Fin N)
    (h : Mixed.price (u₁) i.val + Mixed.price (u₁) j.val = 0) :
    Fold.edgeAt (Level.count (X₁)) (Mixed.row (a₁)) i.val j.val =
      (matrixForm D.form).val ((c₁) i) ((c₁) j) := by
  rw [Fold.edgeAt]
  split
  next k => exact first r stack q eq g z b w rem v i j k h
  next k =>
    split
    next e =>
      rw [first r stack q eq g z b w rem v j i e ((add_comm ..).trans h),zero_sub]
      exact (D.form.skew _ _).symm
    next e =>
      exact (Harbor.pale r stack q eq g w i j (not_lt.mp k) (not_lt.mp e)).symm

theorem stored : Mixed.Stored d B z₀ (Harbor.align θ) (c₁) (a₁) :=
  ⟨fun i _ _ _ e => Option.some.inj ((g i).inj e),
    fun l _ => Harbor.own stack g l,fun l _ => Harbor.cover r stack q eq g l,
    fun l _ => Harbor.color g l,Harbor.row stack g w,
    fun l h a => (Harbor.active stack g w l h a).1,
    fun l h a => (Harbor.active stack g w l h a).2.1,
    fun l h a => (Harbor.active stack g w l h a).2.2,
    Harbor.inactive (ψ:=ψ) (z:=state M W false) r w,
    full r stack q eq g z b w rem v⟩

end NR15.Flag.Ordered.Bottom.Pass.Pier
