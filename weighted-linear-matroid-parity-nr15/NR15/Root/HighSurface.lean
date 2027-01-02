import NR15.Root.HighProbe
import NR15.Root.HighChart

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Range
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Ordinary
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}
  {J : Selection p} {S : Selection r} {A B : Mat F r p} {v : Fin p × Bool → ℤ}
  {L : Prices r h} {c : Fin p → ℤ}
  {N : Family F (Fin n) (Name p S)} {R : Hubs N (Name p S)}
  {e : LocalAxes J S ≃ Fin r} {place : End p S → Fin n} {f : Fin n → Prop}
  {z : Ordinary.Key F}

def line (L : Prices r h) (S : Selection r) (T : Fin p → Fin r → ℤ) (k : Fin r) : Name p S → ℤ :=
  Sum.elim (fun i => T i k) (fun i => 2*L.dist k i.val)

theorem evaluate (q : Ordinary.Physical B e R place f)
    (j₀ : J = ∅) (s : S = univ)
    {T : Fin p → Fin r → ℤ} (w : Carries L B v T)
    (x y : End p S) (d : N.B (place x) (place y) ≠ 0) (k : Fin r) :
    |line L S T k x.1 - line L S T k y.1| ≤
      endFee J S (Legs.rowPrice L) v x + endFee J S (Legs.rowPrice L) v y := by
  subst J S
  have l (i : LocalAxes (∅ : Selection p) (univ : Selection r)) (a : Fin p) (b : Bool)
      (d : N.B (place (rowEnd p i)) (place (realName a b)) ≠ 0) :
      |line L univ T k (rowEnd p i).1 - line L univ T k (realName a b).1| ≤
        endFee ∅ univ (Legs.rowPrice L) v (rowEnd p i) +
          endFee ∅ univ (Legs.rowPrice L) v (realName a b) := by
    rcases i with ⟨i,l⟩|i
    · exact (notMem_empty _ i.property).elim
    rw [q.rect _ _ (notMem_empty _),Prime.unit_chart] at d
    simpa [endFee,rowEnd,unitName,realName,line] using w a b i.val d k
  have r₁ : ¬dummy x := fun h => d (q.isolated.silent _ ((q.mask _).mpr h) _)
  have r' : ¬dummy y := fun h => d (by
    rw [N.form.entry,q.isolated.silent _ ((q.mask _).mpr h),neg_zero])
  have split (z : End p (univ : Selection r)) (a : ¬dummy z) :
      (∃ i : LocalAxes (∅ : Selection p) univ, z = rowEnd p i) ∨
      ∃ j, j ∉ (∅ : Selection p) ∧ ∃ c, z = realName j c :=
    (fee_split ∅ z).imp_right (fun g => g.resolve_right a)
  rcases split x r₁ with ⟨i,rfl⟩|⟨i,yi,c,rfl⟩ <;>
    rcases split y r' with ⟨j,rfl⟩|⟨j,yj,b,rfl⟩
  · exact (d (q.rows _ _)).elim
  · exact l _ _ _ d
  · rw [add_comm,abs_sub_comm]
    exact l _ _ _ (by rwa [N.form.entry,neg_ne_zero])
  exact (d (q.cols _ _ yi yj _ _)).elim

theorem established (u : Strong L B v) (q : Ordinary.Physical B e R place f)
    (j : J = ∅) (s : S = univ) (g : 0 < r)
    (a : InputOK R z.1.1) (sur : Function.Surjective place)
    (p₀ : ∀ x : End p S, z.1.2 (place x).val = endFee J S (Legs.rowPrice L) v x)
    (r₀ : ∀ i : ↥S, z.2 i.val.val = (place (unitName p i)).val) :
    Local L S (Branched.seed z) := by
  have : Nonempty (Fin r) := ⟨⟨0,g⟩⟩
  obtain ⟨t,w⟩ := u.carries
  let b := Equiv.ofBijective place ⟨q.inj,sur⟩
  let V := fun (k : Fin r) (i : Fin n) => line L S t k (b.symm i).1
  have d : Gap.bounded V := fun i j => (Set.finite_range _).bddAbove
  have o (k : Fin r) (x : End p S) : V k (place x) = line L S t k x.1 :=
    congrArg (fun y => line L S t k y.1) (b.symm_apply_apply x)
  have c (x : End p S) : Wedge.home R (place x) = place (x.1,true) := by
    rcases x with ⟨x,_|_⟩
    · rw [←q.tip_slot,←q.hub_slot];rfl
    rw [←q.hub_slot,Wedge.home,R.own]
  rw [local_rewrite (z:=Branched.seed z) (n:=n) a.length]
  refine ⟨Gap.sup V d,⟨?_,?_⟩,?_⟩
  · intro i j e
    rw [(printed (z:=Branched.start (Branched.seed z) 0) a).1] at e
    obtain ⟨a,rfl⟩ := sur i
    obtain ⟨b,rfl⟩ := sur j
    rw [c,c] at e
    have m := congrArg Prod.fst (q.inj e)
    exact le_antisymm (Gap.upper d _ _ _ (fun k => by rw [o,o,m,sub_self,abs_zero]))
      (Gap.sup V d |>.nn _ _)
  · intro i j h
    rw [(printed (z:=Branched.start (Branched.seed z) 0) a).2] at h
    obtain ⟨a,rfl⟩ := sur i
    obtain ⟨b,rfl⟩ := sur j
    apply Gap.upper
    intro k
    change _ ≤ z.1.2 (place a).val + z.1.2 (place b).val
    rw [o,o,p₀,p₀]
    exact evaluate q j s w a b h k
  intro i u j v a b l m
  have l' : a = place (unitName p ⟨i,u⟩) := Fin.ext (l.symm.trans (r₀ ⟨i,u⟩))
  have m' : b = place (unitName p ⟨j,v⟩) := Fin.ext (m.symm.trans (r₀ ⟨j,v⟩))
  rw [l',m']
  refine le_trans ?_ (Gap.single d _ _ i)
  rw [o,o]
  simp only [line,unitName,Sum.elim_inr,Prices.dist_self,mul_zero,zero_sub,abs_neg]
  exact le_abs_self _

end Range
end NR15.Root.High
