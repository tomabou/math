import NR15.Root.HiShelter
import NR15.Mast.Broad
import NR53.InitLabPeriodMotionFixed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n r p h : ℕ} {A : Mat F r p}
  {J : Selection p} {S : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {C : Matrix (Fin n) (Fin n) F} {i : Fin n}
  {z y : Depot F} {x : Tableau F} {v : Addr} {l : Ordinary.Answer}
  {d₀ : Packing.IndexStack F} {live : Mem Bool} {b : Mem ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {M : Fin n → Fin n}
  {g : ↥S → Fin n} {τ : Reprice.Task (Ordinary.Name p S) n} {q : Fin n → ℤ}
open NR53.Phys.Bands

structure Ride (n : ℕ) (z y : Depot F) : Prop where
  old : z.1.1.1.1.1 = n
  size : y.1.1.1.1.1 = n
  rows : y.1.1.1.1.2 = z.1.1.1.1.2
  travel : Shelter.Across (deck n (Branched.start z 0)) (deck n (Branched.start y 0)) 2
  price : ∀ i : Fin n, 2 < (z.2 i.val).2.1 →
    leafPrice n (Branched.start y 0) i = leafPrice n (Branched.start z 0) i

theorem real_leg (c : Branched.Chart A w J S L z R P f M g)
    (h₀ : Branched.Source A w J S τ C q z) (e : 0 < (z.2 i.val).2.1) :
    τ.name i ∈ realPairs p S := by
  have m : i ∈ Set.range (layout τ).leg :=
    Classical.byContradiction (fun a => e.ne' (h₀.flat_other c i a))
  obtain ⟨⟨j,b⟩,rfl⟩ := m
  change τ.name (τ.place (.inl j,b)) ∈ _
  change (τ.place.symm _).1 ∈ _
  rw [Equiv.symm_apply_apply]
  exact mem_image_of_mem _ (mem_univ _)

theorem surcharge (u : Branched.Filed τ C q z) (l : ∀ i : Fin r, live i.val = true ↔ i ∈ S)
    (mem : τ.name i ∈ realPairs p S) :
    leafPrice n (Branched.start (increase z r live b) 1) i =
    leafPrice n (Branched.start z 0) i := by
  have m : Ordinary.adds z.1.1.1.1.1 r live z.1.2 b i.val = 0 := by
    rw [Ordinary.adds,u.length,tab_in _ _ i.isLt,totalN]
    apply sum_eq_zero
    intro j _
    split
    next k =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at k
      let a := (⟨j,(l j).mp k.1⟩ : ↥S)
      exact ((not_temporary rfl mem).2 a (Fin.ext ((u.addr a).symm.trans k.2))).elim
    · rfl
  have y : (Ordinary.raised z.1.1 r live z.1.2 b).2 i.val = z.1.1.2 i.val := by
    have t : i.val < z.1.1.1.1.1 := by rw [u.length];exact i.isLt
    simp only [Ordinary.raised,tab_in _ _ t,m,Nat.cast_zero,mul_zero,add_zero]
  exact congrArg (fun p => originalPrice i (currentPin n (Branched.start z 0) i) p (z.2 i.val)) y

theorem ride (z₀ : Branched.Source A w J S τ C q z)
    (c : Branched.Chart A w J S L z R P f M g)
    (sel : ∀ i : Fin r, live i.val = true ↔ i ∈ S)
    (a : Branched.Ready A w J S (Ordinary.shift L' 1) (increase z r live b))
    (h' : Feasible A w L' J S) : Ride n z (moved (increase z r live b) 1) := by
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,u⟩ := a
  have sz : N = n := u.length.symm.trans z₀.filed.length
  subst N
  have h := Front.walk (u.stacked 1)
  have tr := z₀.filed.adjust (b:=b) sel
  have e := h.finished.2.2
  have dep := tr.trace.depth
  refine ⟨z₀.filed.length,(congrArg Prod.fst e).trans z₀.filed.length,
    congrArg Prod.snd e,Shelter.across h dep,?_⟩
  intro i m
  have w := real_leg c z₀ ((by decide : 0 < 2).trans m)
  obtain ⟨_,_,_,_,_,_,_,v,_⟩ := h.portals (u.portals h') u.bij
  have f := Bound.closed_price v (mt (tr.marked u i).mp (not_temporary rfl w).1)
    (increase z r live b).1.2
  exact f.trans ((Shelter.settled h dep m).trans (surcharge z₀.filed sel w))

end Logbook
end NR15.Root.High
