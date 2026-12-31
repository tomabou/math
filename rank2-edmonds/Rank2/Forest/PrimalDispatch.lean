import Rank2.Forest.PrimalSmall

/-! Dispatch over possible small characteristics. Each prime branch has
the same size of output matrices. All tests are scalar zero tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Extension Pencil Code Run

variable {R : ResultLaw} {n p m d k w D : ℕ} {K : Type} [Field K] [DecidableEq K]
    {P : Worker d n p m} {H : ℕ → ℕ}

def smallW (D d n p m w : ℕ) :=
  loadW d n p m (logarithm d) + factor D d * w

theorem branches (hD : Available D) (hP : Does R P w H) :
    ∃ Q : Fin d → Compose d n p m (logarithm d), ∀ i : Fin d, i.val.Prime →
      Branch R i.val (Q i) (smallW D d n p m w) := by
  let k := logarithm d
  have hk : 0 < k := logarithm_pos d
  obtain ⟨u,t,hu,ht⟩ := hD k hk
  suffices ∀ i : Fin d, ∃ q : Compose d n p m k, i.val.Prime →
      Branch R i.val q (smallW D d n p m w) by
    choose q hq using this
    exact ⟨q,hq⟩
  intro i
  by_cases hp : i.val.Prime
  · let _ : Fact i.val.Prime := ⟨hp⟩
    have hd : d ≤ i.val^k :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le.trans
        (Nat.pow_le_pow_left hp.two_le _)
    obtain ⟨q,hq⟩ := small hu hk i.isLt.le hd hP
    refine ⟨q,fun _ K L _ _ _ _ _ f a => ?_⟩
    obtain ⟨ho,hw⟩ := hq K L f a
    exact ⟨ho,hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul_left 18 ht) 6)) _)⟩
  · exact ⟨P.seq (direct n p m k),fun he => (hp he).elim⟩

section
variable (A : Compose d n p m k) (Q : Fin d → Compose d n p m k)

def chooseBranch : List (Fin d) → Compose d n p m k
  | [] => A
  | i::l =>
    if i.val.Prime then
      .cond (.isZero (.atIdx .fst i)) (Q i) (chooseBranch l)
    else chooseBranch l

theorem dispatched (g : Gauge K) (a : Data n p m K) (l : List (Fin d)) :
    let x : Ask d n p m K := (residues d K,a)
    ∃ q : Compose d n p m k, (let t := q.run (height g) x
      Meets ((chooseBranch A Q l).run (height g) x) t.val (4*l.length+t.work) t.peak) ∧
      ((q = A ∧ ∀ i ∈ l, i.val.Prime → residues d K i ≠ 0) ∨
       ∃ i ∈ l, i.val.Prime ∧ q = Q i ∧ residues d K i = 0) := by
  dsimp only
  let x : Ask d n p m K := (residues d K,a)
  induction l with
  | nil =>
    refine ⟨A,?_,.inl ⟨rfl,by simp⟩⟩
    simp [chooseBranch,Meets]
  | cons i l ih =>
    rw [chooseBranch]
    by_cases hi : i.val.Prime
    · rw [ite_eq_left hi]
      have ht : Meets ((Code.isZero (.atIdx .fst i) : Code (Ask d n p m) _).run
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

theorem valid_small {r : ℕ} {Q : Compose d n p m k} (hq : Branch R r Q w)
    (hp : r.Prime) (hz : (r : K) = 0) (a : Data n p m K) :
    let t := exec Q (residues d K,a)
    R.Valid a t.val ∧ t.work ≤ w := by
  let _ : CharP K r := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  obtain ⟨ho,hw⟩ := hq K (AlgebraicClosure K) (algebraMap K _) a
  refine ⟨⟨ho.1,fun L _ _ f => (hq K L f a).1.2,?_⟩,hw⟩
  intro hc
  have := congrArg (fun z : K => z) hz
  exact False.elim (hp.ne_zero (Nat.cast_eq_zero.mp this))

end Rank2.Primal

