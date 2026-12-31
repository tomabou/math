import Rank2.Local.Fail
import Rank2.Direct.Module

/-! Scalar two-term relations determine the entire row space. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

def Must (H : (T → K) → Prop) (t : Eqn m K) : Prop := ∀ v, H v → t.Holds v
def Follows (H : (T → K) → Prop) (v : T → K) : Prop :=
  ∀ t, Must H t → t.Holds v
def Closed (H : (T → K) → Prop) := ∀ v, Follows H v → H v

variable {H : (Line m → K) → Prop} {s : Support m}

theorem Follows.nonzero (hv : Follows H v) (he : v e ≠ 0) :
    ∃ u, H u ∧ u e ≠ 0 := by
  by_contra! h
  apply he
  simpa [Eqn.Holds] using hv ⟨e,e,0⟩ (fun u hu => by simp [Eqn.Holds,h u hu])

theorem Follows.linear (hv : Follows H v)
    (he : ∀ u, H u → u e = c * u r) : v e = c * v r :=
  hv ⟨e,r,c⟩ he

theorem quiet_narrow (h : ClassAt B D i s) (hv : Follows (Quiet B D) v) :
    Quiet B D (cut v s) := by
  by_cases hz : cut v s = 0
  · rw [hz]; exact quiet_zero .. 
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hz
  obtain ⟨hs,hr'⟩ := cut_hit hr
  obtain ⟨u,hu,hu'⟩ := hv.nonzero hr'
  have hh : cut v s = (v r / u r) • cut u s := by
    funext t
    cases ht : s t.1
    · simp [cut,ht]
    · have he : v t = (u t / u r) * v r := by
        apply hv.linear
        intro w hw
        rw [div_mul_eq_mul_div,eq_div_iff hu']
        simpa only [cut,ht,hs,ite_true,mul_comm] using h.line hw hu t r
      simp only [cut,ht,ite_true,Pi.smul_apply,smul_eq_mul,he,div_mul_eq_mul_div,
        mul_comm (v r)]
  rw [hh]
  exact (h.project hu).scale _

theorem quiet_closed (B : Mid m K) (D : Matrix T J K) : Closed (Quiet B D) := by
  intro v hv
  obtain ⟨P,hp⟩ := (full_quiet B D).pattern
  rw [rebuild P v]
  apply Quiet.add
  · apply quiet_sum
    intro l _
    by_cases hh : ∃ i, P.slice l i = true
    · obtain ⟨i,hi⟩ := hh
      apply quiet_narrow (i:=i) _ hv
      exact ⟨hi,fun {w} hw => (classes (full_quiet B D) hp l).row ⟨w,hw⟩,
        fun ha hb => of_parallel (narrow hp _) ha hb⟩
    · have he : cut v (P.slice l) = 0 := by
        push Not at hh; funext r; simp [cut,hh]
      rw [he]; exact quiet_zero ..
  · apply quiet_sum
    intro r _
    cases he : P.active r.1
    · rw [ite_eq_right (by decide : ¬false = true)]
      rcases hp.inactive _ he with h|h
      · have hr : v r = 0 := by
          by_contra hr
          obtain ⟨w,hw,hw'⟩ := hv.nonzero hr
          have ht : genL (blanket B D) B ⟨w,hw⟩ r = 0 := congrFun (h r.2) ⟨w,hw⟩
          apply hw'
          change blanket B D ⟨w,hw⟩ r = 0
          rw [← sp_left (A:=blanket B D) (B:=B) ⟨w,hw⟩ r,ht,mul_zero,sp_zero]
        rw [hr,zero_smul]; exact quiet_zero ..
      · have ht : Quiet B D (Pi.single r 1) := single_silent r (h r.2)
        exact ht.scale _
    · simp only [ite_true]; exact quiet_zero ..

theorem clip_closed (B : Mid m K) (D : Matrix T J K) (P : Area m) :
    Closed (Clip B D P) := quiet_closed _ _

end Rank2.Local
