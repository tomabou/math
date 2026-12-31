import Rank2.Forest.GridSmall

/-! The characteristic dispatch reuses the budget of point output.
The extra input scalar is cheaper to load than the former projector
and output tuple are to emit. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Extension Pencil Code Run

variable {full : Bool} {n p m d w D : ℕ} {K : Type} [Field K] [DecidableEq K]
    {P : Worker d n p m} {H : ℕ → ℕ}

def smallW (D d n p m w : ℕ) :=
  Primal.directW m (logarithm d) + Primal.smallW D d n p m w

theorem branches (hD : Available D) (hP : Does full P w H) :
    ∃ Q : Fin d → Worker d n p m, ∀ i : Fin d, i.val.Prime →
      Branch full i.val (Q i) (smallW D d n p m w) := by
  let k := logarithm d
  have hk : 0 < k := logarithm_pos d
  obtain ⟨u,t,hu,ht⟩ := hD k hk
  suffices ∀ i : Fin d, ∃ q : Worker d n p m, i.val.Prime →
      Branch full i.val q (smallW D d n p m w) by
    choose q hq using this
    exact ⟨q,hq⟩
  intro i
  by_cases hp : i.val.Prime
  · let _ : Fact i.val.Prime := ⟨hp⟩
    have hd : d ≤ i.val^k :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le.trans
        (Nat.pow_le_pow_left hp.two_le _)
    obtain ⟨q,hq⟩ := small hu hk i.isLt.le hd hP
    refine ⟨q,fun _ K L _ _ _ _ _ f a α hα => ?_⟩
    obtain ⟨ho,hw⟩ := hq K L f a α hα
    have hv : (18*t+6)*w ≤ factor D d * w :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 18 ht) 6)
    exact ⟨ho,hw.trans (by unfold smallW Primal.directW Primal.smallW;unfold k at *;omega)⟩
  · exact ⟨P,fun he => (hp he).elim⟩

section
variable {X Y : Wire} (A : Code (Both (Point d) X) Y) (Q : Fin d → Code (Both (Point d) X) Y)

def chooseBranch : List (Fin d) → Code (Both (Point d) X) Y
  | [] => A
  | i::l =>
    if i.val.Prime then
      .cond (.isZero (.atIdx .fst i)) (Q i) (chooseBranch l)
    else chooseBranch l

theorem dispatched (g : Gauge K) (a : X K) (l : List (Fin d)) :
    let x : Both (Point d) X K := (residues d K,a)
    ∃ q : Code (Both (Point d) X) Y, (let t := q.run (height g) x
      Meets ((chooseBranch A Q l).run (height g) x) t.val (4*l.length+t.work) t.peak) ∧
      ((q = A ∧ ∀ i ∈ l, i.val.Prime → residues d K i ≠ 0) ∨
       ∃ i ∈ l, i.val.Prime ∧ q = Q i ∧ residues d K i = 0) := by
  dsimp only
  let x : Both (Point d) X K := (residues d K,a)
  induction l with
  | nil =>
    refine ⟨A,?_,.inl ⟨rfl,by simp⟩⟩
    simp [chooseBranch,Meets]
  | cons i l ih =>
    rw [chooseBranch]
    by_cases hi : i.val.Prime
    · rw [ite_eq_left hi]
      have ht : Meets ((Code.isZero (.atIdx .fst i) : Code (Both (Point d) X) _).run
          (height g) x) (decide (residues d K i = 0)) 3 0 := ⟨rfl,le_rfl,le_rfl⟩
      by_cases hz : residues d K i = 0
      · refine ⟨Q i,?_,.inr ⟨i,List.mem_cons_self,hi,rfl,hz⟩⟩
        let t := (Q i).run (height g) x
        have hr : Meets t t.val t.work t.peak := ⟨rfl,le_rfl,le_rfl⟩
        rw [decide_eq_true hz] at ht
        apply Meets.weaken (w := 3+(1+t.work)) (h := max 0 t.peak)
        · exact cond_meets ht hr
        · rw [List.length_cons]; unfold t x; omega
        · rw [Nat.zero_max]
      · obtain ⟨q,hq,hh⟩ := ih
        refine ⟨q,?_,?_⟩
        · rw [decide_eq_false hz] at ht
          let t := q.run (height g) x
          apply Meets.weaken (w := 3+(1+(4*l.length+t.work))) (h := max 0 t.peak)
          · exact cond_meets ht hq
          · rw [List.length_cons]; unfold t x; omega
          · rw [Nat.zero_max]
        · rcases hh with ⟨rfl,h⟩|⟨j,hj,hp,he,hjz⟩
          · refine .inl ⟨rfl,fun j hj => ?_⟩
            rcases List.mem_cons.mp hj with rfl|he
            · exact fun _ => hz
            · exact h j he
          · exact .inr ⟨j,List.mem_cons_of_mem _ hj,hp,he,hjz⟩
    · rw [ite_eq_right hi]
      obtain ⟨q,hq,hh⟩ := ih
      refine ⟨q,hq.weaken (by rw [List.length_cons]; omega) le_rfl,?_⟩
      rcases hh with ⟨rfl,h⟩|⟨j,hj,hp,he,hjz⟩
      · refine .inl ⟨rfl,fun j hj hp => ?_⟩
        rcases List.mem_cons.mp hj with rfl|he
        · exact (hi hp).elim
        · exact h j he hp
      · exact .inr ⟨j,List.mem_cons_of_mem _ hj,hp,he,hjz⟩

end

theorem valid_small {r : ℕ} {Q : Worker d n p m} (hq : Branch full r Q w)
    (hp : r.Prime) (hz : (r : K) = 0) (a : Data n p m K) {α : K} (ha : Third α) :
    let t := exec Q (residues d K,a,α)
    Valid full a α t.val ∧ t.work ≤ w := by
  let _ : CharP K r := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  exact hq K (AlgebraicClosure K) (algebraMap K _) a α ha

end Rank2.Triple
