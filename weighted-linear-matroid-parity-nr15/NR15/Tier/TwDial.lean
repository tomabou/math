import NR15.Tier.TwBill
import NR15.Tier.TqActive
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius.March
open NR53 Finset Front Classical NR15.Chamber
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ}
set_option maxHeartbeats 700000

open Matrix Skew Skew.Hubs Wedge Phys NR53.Repair NR15.Chamber.Pulse
variable {n : ℕ} {i j s : Fin n} {d : Fin n → ℤ} {t : ℤ}
  {U H : Type} [Fintype U] {B : Family F (Fin n) U} {A : Hubs B H}
  {z : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look A z P}
  {x : Seat F}

structure Dial (x : Seat F) (s : Fin n) (d : Fin n → ℤ) (t : ℤ)
    (A : Hubs B H) (z : Cabinet F) : Prop where
  width : March.width x = n
  rows : ∀ i : Fin n, i.val < March.rows x ↔ shade n z i = true
  rem : March.rem x = leftTime z
  time : March.time x = t
  dates : ∀ i : Fin n, arrival x i.val = d i
  pivot : ∀ i : Fin n, pivots x i.val = (Wedge.home A i).val
  root : node x = s.val
  cmd : cue x = Small.Screen.nextCmd z
  head : x.1.1.1.1.1.1 = (Uncut.thin z).1.1.1.1

theorem Dial.leader (u : Dial x s d t A z) : leader x = (Wedge.home A s).val := by
  rw [March.leader,u.root,u.pivot]

theorem Dial.in_core (u : Dial x s d t A z) (i : Fin n) :
    pivots x i.val = March.leader x ↔ A.ofAxis i = A.ofAxis s := by
  rw [u.pivot,u.leader,Fin.val_inj,home_iff]

theorem Dial.big (u : Dial x s d t A z) :
    2 < volume x ↔ A.Broad (A.ofAxis s) := by
  let a := fun i => A.ofAxis i = A.ofAxis s
  have q : volume x = (univ.filter a).card := by
    rw [volume,totalN,u.width]
    have e (i : Fin n) : inside x i.val = if a i then 1 else 0 := by
      unfold inside;exact if_congr (u.in_core i) rfl rfl
    simp_rw [e]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [q,two_lt_card_iff]
  constructor
  · rintro ⟨i,j,k,e,f,g,l,r,h⟩
    exact broad_three i j k (mem_filter.mp e).2 (mem_filter.mp f).2 (mem_filter.mp g).2
      l h r.symm
  intro b
  obtain ⟨i,j,q,t,x,y,l⟩ := b.two
  exact ⟨i,j,A.hub _,mem_filter.mpr ⟨mem_univ _,q⟩,mem_filter.mpr ⟨mem_univ _,t⟩,
    mem_filter.mpr ⟨mem_univ _,A.own _⟩,l,x,y⟩

theorem Dial.no_off (u : Dial x s d t A z) :
    stray x = 0 ↔ ∀ i : Fin n, shade n z i = true → d i ≤ t → A.ofAxis i = A.ofAxis s := by
  rw [stray,totalN,u.width,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le _)]
  simp only [off,u.rows,u.dates,u.time,ne_eq,u.in_core,ite_eq_right_iff,one_ne_zero,imp_false,
    not_and,not_not,mem_univ,true_implies]

theorem Dial.run (u : Dial x s d t A z) (w : Look A z P) :
    run x = true ↔ Active w s d t ∧ w.guide.point s = Wedge.home A s := by
  have v : warm x = true ↔ w.guide.stage.level s = 2 := by
    rw [warm,u.root,u.cmd];exact w.wide s
  have e : static x = true ↔ w.guide.stage.pin s = Wedge.home A s := by
    rw [static,u.root,u.cmd,u.leader,decide_eq_true_eq]
    change pinAt _ (contact z) _ = _ ↔ _
    rw [u.head]
    change pinAt z.1.1.1.1 (contact z) _ = _ ↔ _
    rw [w.pin,Fin.val_inj]
  have l (a : w.guide.stage.level s = 2) : w.guide.stage.pin s = w.guide.point s :=
    ite_eq_left ((w.guide.hot s).mp a)
  simp only [March.run,Bool.and_eq_true,decide_eq_true_eq,e,v,u.big,u.no_off]
  exact ⟨fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨⟨b,a,c⟩,(l a).symm.trans d⟩,
    fun ⟨a,d⟩ => ⟨⟨⟨a.hot,a.big⟩,a.inside⟩,(l a.hot).trans d⟩⟩

end NR15.Radius.March
