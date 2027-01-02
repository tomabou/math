import NR15.Tier.FoldSplit
/-! A synchronized physical opening proves the contact formula for
every depth. All of these openings are proof-only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

def Reached (x : Cabinet F) (B A C : Square F n) (ρ : Fin n → Fin n)
    (τ : Reprice.Task G n) (f : L → G) (pay : L → ℤ) (d : ℕ) :=
  ∃ (U H : Type) (_ : Fintype U) (D : Skew.Family F (Fin n) U) (R : Hubs D H)
    (P : H → FamilyOut F (Fin n)) (h : Fin n → Pile F) (π : Fin n → ℤ)
    (T : Set H) (Y : Square F n) (M : (Fin n → F) →ₗ[F] (Fin n → F)),
    Drain.Data B τ f pay R π (Front.paint n x.1.1) h P T ∧ Slice x d R π h ∧
    Uncut A ρ h (Wedge.home R) D.B Y M ∧
    ∀ i j, Near x d i j → trace x C d i j = shade x Y i j

theorem arrive (p : Level.Sound n x)
    (a : Reached x B A C ρ τ f₀ pay 0) (d : ℕ) : Reached x B A C ρ τ f₀ pay d := by
  induction d with
  | zero => exact a
  | succ d ih =>
    obtain ⟨U,H,inst,D,R,P,h,π,T,Y,M,y,v,q,u⟩ := ih
    let : Fintype U := inst
    obtain ⟨z⟩ := Drain.layer y.saved y.odd
    obtain ⟨N,w⟩ := Uncut.pop (A:=A) (root:=ρ) (C:=Y) (M:=M) z ⟨parent q.chart,q.inject,q.all⟩ y.clean
    exact ⟨_,_,inferInstance,_,_,_,_,_,_,_,N,y.lower z,v.lower y z,w,fun _ _ a =>
      lift y v z p u (back p a)⟩

structure Physical (x : Cabinet F) (C : Square F n) : Prop where
  diag : ∀ i, C i i = 0
  root : ∃ Y, C = shade x Y
  lower : ∀ d i j, Both x d i j →
    ∃ Y, trace x C (d+1) i j = shade x Y i j ∧ trace x C (d+1) j i = shade x Y j i
  outer : ∀ i j : Fin n, Level.label x i.val 0 ≠ Level.label x j.val 0 →
    C i j = Front.edge x.1.1.1.1 i.val j.val
  pinned : ∀ (d : ℕ) (i : Fin n), d < Level.depth x i.val →
    Level.label x i.val d = i.val → Slice.scalar x d i.val = 0
  inner : ∀ d i j, Apart x d i j →
    IndexStack.wide (Level.head x i d) (Level.cell x d (Level.head x i d)) ∧
    trace x C (d+1) i j = Slice.inside x d i.val j.val

theorem initial [Fintype U] (p : Level.Sound n x) (b : Stacked R x P)
    (y : Drain.Data B τ f₀ pay R (evalAt n x.1.1.1.2)
      (Front.paint n x.1.1) (piles n x) P T)
    (q : Uncut A ρ (piles n x) (Wedge.home R) D.B C M) :
    Physical x (shade x C) := by
  have first : Reached x B A (shade x C) ρ τ f₀ pay 0 :=
    ⟨U,H,inferInstance,D,R,P,_,_,_,C,M,y,Slice.start b,q,fun _ _ _ => rfl⟩
  refine ⟨shade_diag _ _,⟨C,rfl⟩,?_,?_,?_,?_⟩
  · intro d i j a
    obtain ⟨U,H,inst,D,R,P,l,π,T,Y,M,y,v,q,u⟩ := arrive p first d
    obtain ⟨z⟩ := Drain.layer y.saved y.odd
    exact ⟨Uncut.change Y z.L,lift y v z p u a,lift y v z p u ⟨a.2.1,a.1,a.2.2.symm⟩⟩
  · intro i j h
    have t : Wedge.home R i ≠ Wedge.home R j := by
      intro e
      exact h ((b.root.data.hub i).trans ((congrArg Fin.val e).trans (b.root.data.hub j).symm))
    rw [b.root.data.mat]
    apply shadow D.form (q.exterior t) (q.exterior (Ne.symm t))
    intro u
    have m := b.root.data.color i j u
    simp only [Front.paint,m]
    split <;> simp_all
  · intro d i h e
    obtain ⟨U,H,inst,D,R,P,l,π,T,Y,M,y,v,q,u⟩ := arrive p first d
    obtain ⟨z⟩ := Drain.layer y.saved y.odd
    exact pinned y v z h e
  intro d i j a
  obtain ⟨U,H,inst,D,R,P,h,π,T,Y,M,y,v,q,u⟩ := arrive p first d
  let : Fintype U := inst
  obtain ⟨z⟩ := Drain.layer y.saved y.odd
  obtain ⟨N,w⟩ := Uncut.pop (A:=A) (root:=ρ) (C:=Y) (M:=M) z ⟨parent q.chart,q.inject,q.all⟩ y.clean
  refine ⟨broad y v z p a,?_⟩
  rw [lift y v z p u a.1,unmasked y v z a w]
  exact (v.entry y z a.1.1 ((home_iff R i j).mp (a.1.near.same v))).symm

end Wave
end NR15.Tier.Fold
