import Rank2.Forest.BristleSelect
import Rank2.Forest.Boolean

/-! Determine which pivot labels belong to a selected component.
The resulting mask is the actual row domain of the supplement solver. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Bristle
open Elim Code Run Polynomial Thin Internal Space
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    {m p k n c h w : ℕ} {ε D : ℝ} {P : ℕ[X]} {A : Wire}
    {Y : Memory m p} {e : I → Line m} {y : Bank A I (Line m)}
    {x : A K} {g : Gauge K} {U : Matrix I (Line m) K}


omit [DecidableEq I] in
theorem decideOn (hs : Supplied m k c P) (Y : Memory m p) (e : I → Line m)
    (y : Bank A I (Line m)) :
    ∃ q : Finset Y.nodes → Select A (Index Y),
    ∀ (K : Type) [Field K] [DecidableEq K] [DecidableEq I] (g : Gauge K) (x : A K)
      (h : ℕ) (U : Matrix I (Line m) K), Reduced e U → Delivers g y x U 4 h → 2 ≤ h →
      Selects g (q (Ballot.targets Y k)) x (Certified Y k e U) (2*m*Fintype.card I+Fintype.card I*c) (P.eval (m+k+h)) := by
  let B := fun i : Y.nodes => block (Y.forest.set i)
  let T := fun i => InsideRows (B i) e
  let D := fun (flags : I → Bool) => {t // flags t = true}
  let a := fun i flags => (fun (t : D flags) j => Turn.off (B i) y t.val j)
  choose f hf using fun i flags => hs (D flags) A (a i flags)
  let scan := fun i (t : I) => (Code.flag (B i (e t)) : Code A Flag)
  let mask : Finset Y.nodes → Y.nodes → Select A (Choice (Line m)) :=
    fun S i => if i ∈ S then (Flow.readFlags (scan i)).bind (f i) else .label (blank _)
  let q := mask (Ballot.targets Y k)
  refine ⟨fun S => Flow.collect (mask S),?_⟩
  intro K _ _ _ g x h U hr hy hh
  let Ok := fun i (v : Choice (Line m)) =>
    v.1 ≤ Fintype.card (T i) ∧ (i ∉ Ballot.targets Y k → v.1 = 0) ∧
      (i ∈ Ballot.targets Y k → Space.Hits (supplement (B i) e U) v.2)
  have hu (i : Y.nodes) : Selects g (q i) x (Ok i) (Fintype.card I*2+Fintype.card (T i)*c)
      (P.eval (m+k+h)) := by
    unfold q mask
    split
    · next hi =>
      have ht := (block_bound hr (Y.forest.set i)).trans
        (Nat.mul_le_mul_left 2 (Ballot.target.mp hi).2)
      have ha := ((Turn.off_ok hy hh (B i)).rows (U := T i) Subtype.val id)
      have hv (t : I) : Meets ((scan i t).run (height g) x) (B i (e t)) 1 0 :=
        ⟨rfl,le_rfl,le_rfl⟩
      refine ((read_flags hv).bind ?_).weaken le_rfl (max_le (Nat.zero_le _) le_rfl)
      rintro _ rfl
      exact (hf i _ ht K g x h _ ha).change fun _ hv =>
        ⟨hv.1,fun hn => (hn hi).elim,fun _ => hv.2⟩
    · next hi =>
      exact Selects.label ⟨Nat.zero_le _,fun _ => rfl,fun he => (hi he).elim⟩
  have ht := Selects.collect (F := q) (U := Ok) (v := fun i => Fintype.card I*2+Fintype.card (T i)*c) hu
  rw [Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ,nsmul_eq_mul,
    ← Finset.sum_mul] at ht
  have hn : Fintype.card Y.nodes ≤ m := Y.cover.bound.trans (Charge.count_le _)
  have hb : Fintype.card Y.nodes * (Fintype.card I * 2) ≤ 2*m*Fintype.card I :=
    (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
  exact (ht.weaken (Nat.add_le_add hb (Nat.mul_le_mul_right _
    (total_bound _ _ Y.cover.apart))) le_rfl).change
    fun _ hz => ⟨fun i => (hz i).1,fun i => (hz i).2.1,fun i => (hz i).2.2⟩


end Rank2.Forest.Bristle
