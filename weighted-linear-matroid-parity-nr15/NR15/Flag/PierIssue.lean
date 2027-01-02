import NR15.Flag.Pier
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Ordered.Bottom.Pass.Pier
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR53.Phys.Bands NR53.Packing
open NR15.Tier NR15.Run NR15.Tier.Fold
open NR15.Flag.Ordered NR15.Flag.Aux
open scoped Classical
open Sight Course Vault
variable {F : Type} [Field F] [DecidableEq F]
  {N m t : ℕ} {x : Cabinet F} {s : Fin N → ℤ} {i j : Fin N} {a : Fold.Slot x}
  {M : Fold.Panel F} {y : Publication F N (Fin m)} {d : Ledger F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : Fin m → K} (r : Profile M x τ f)
  {E : (Fin N → F) →ₗ[F] (Fin N → F)} {Q : Mix.Reg F N} {ξ : Mem ℕ}
variable {W : Shelf} (z : Library r.sound y s M W E Q ξ)
    {θ : d.Slot → Fin N} (light : Paint x s)

def Delivered (x : Cabinet F) (s : Fin N → ℤ)
    (M : Fold.Panel F) (W : Shelf) (E : (Fin N → F) →ₗ[F] (Fin N → F))
    (Q : Mix.Reg F N) (ξ : Mem ℕ) (i : Fin N)
    (d : Ledger F N (Fin m)) (θ : d.Slot → Fin N) :=
  ∃ X, Under x 0 i s d X ∧
    ∀ (l : Fin d.n) c, c = false ∨ d.tint l = 1 →
      Q c (address M W ξ (θ (some l)).val) (E (X l))

def Issued (x : Cabinet F) (y : Publication F N (Fin m)) (s : Fin N → ℤ)
    (M : Fold.Panel F) (W : Shelf) (E : (Fin N → F) →ₗ[F] (Fin N → F))
    (Q : Mix.Reg F N) (ξ : Mem ℕ) (i : Fin N) :=
  ∃ d : Ledger F N (Fin m), ∃ θ ψ,
    Vault.Registered x y s M (state M W false) ψ i d θ ∧
    Delivered x s M W E Q ξ i d θ

include r z
theorem wide (w : Wide x i) : Issued x y s M W E Q ξ i := by
  obtain ⟨a,p,h⟩ := Vault.root w r.sound
  subst i
  obtain ⟨d,θ,n,X,e,u,k⟩ := z.all a h
  have t := recorded r z e h
  refine ⟨d,θ,Function.extend θ (Ledger.touch (hub r.sound a) d) (axis F),
    ⟨h ▸ e.valid,e.pos.pivot,?_,e.pos.inj,e.pos.color,?_,?_,?_,?_⟩,X,h ▸ u,?_⟩
  · exact fun l => h ▸ e.pos.inside l
  · intro l
    exact e.pos.inj.extend_apply _ _ l
  · intro l; exact congrArg Prod.fst (t l)
  · intro l; exact congrArg (fun a : Entry => a.2.1) (t l)
  · intro l
    change NR15.Root.DNS.Stack.Lists (tags (led M W false) _ _) _
    rw [Vault.tags,t,Vault.ids,ite_eq_right (show d.n-l.val ≠ 0 by omega)]
    exact (e.stores.trace l).read (tag_bound r.sound _)
  intro l c v
  rw [addressed r z e h]
  exact k l c v

theorem binary_data (w : ¬Wide x i) (m : j ∈ Level.cell x 0 i) (v : j ≠ i) :
    Vault.data (led M W false) j.val = (1,wageOn N x 0 j,Fold.Panel.serial M i.val) := by
  have t := blank_index (b:=false) r z m w
  change note M (Vault.index (led M W false)) j.val = _
  rw [note,axis_name r,m.2,ite_eq_right (mt Fin.ext v),t,raw_wage r,root_wage]
  rfl

include light
theorem binary (w : ¬Wide x i) (u : Dyad M x s 0 i d) (q : AtCell x y s 0 i d) :
    Issued x y s M W E Q ξ i := by
  obtain ⟨j,l,_,b,v,g,rfl⟩ := u
  have e := binary_data r z w v g
  rw [b] at e
  obtain ⟨X,h,a⟩ := z.rows i j v
  refine ⟨Ledger.initial F (wageOn N x 0) s l j,extra i (fun _ => j),axis F,
    ⟨q,rfl,?_,?_,fun _ => light j,?_,?_,?_,?_⟩,fun _ => X,
    ⟨fun _ => h.inside,fun _ => h.shade,fun _ => h.grade⟩,?_⟩
  · rintro (_|k)
    · exact q.resident
    exact v
  · rintro (_|k) (_|l) e
    · rfl
    · exact (g (Eq.symm e)).elim
    · exact (g e).elim
    exact congrArg some (Subsingleton.elim (α:=Fin 1) k l)
  · rintro (_|k) <;> rfl
  · intro k
    change (Vault.data (led M W false) j.val).1 = 1 - (k : Fin 1).val
    rw [e,show (k : Fin 1).val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)]
  · intro k
    exact congrArg (fun a : Entry => a.2.1) e
  · intro k
    change NR15.Root.DNS.Stack.Lists (tags (led M W false) (visits N (Level.count x)) j.val)
      (({l} : Finset _).image Fin.val)
    rw [Vault.tags,e,Finset.image_singleton]
    have t : TagTree.Valid W.2 m l.val {l.val} 2 :=
      TagTree.Valid.leaf (z.leaves _ l.isLt) l.isLt
    exact t.read (Nat.le_add_right _ _)
  intro k c t
  change Q c (address M W ξ j.val) (E X)
  rw [address,blank_index r z v w]
  exact a c t

variable {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin N)} {T : Set H}
    {Y : H → Tagged F (Fin N) (Fin m)}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ}
    (stack : Stacked R x P)
    [Fintype U]
    (q : Calendar A τ f pay s R (evalAt N x.1.1.1.2) (piles N x) P T Y)
    (safe : Safe Y T)
    (eq : ∀ i, y 0 i = Y (R.ofAxis i))
include stack q safe eq
theorem issued (k : H) (u : k ∈ T) : Issued x y s M W E Q ξ (R.hub k) := by
  by_cases w : Wide x (R.hub k)
  · exact wide r z w
  obtain ⟨d,h,b⟩ := Calendar.short r q safe (Slice.start stack) eq u (Nat.zero_le _) w
  exact binary r z light w h b

end NR15.Flag.Ordered.Bottom.Pass.Pier
