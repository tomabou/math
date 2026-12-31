import Rank2.Internal.AuditMotion

/-! Sparse verification before and after each motion also runs over
the same fixed array. Its two full scans fit the original charge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Lanes
open Internal Expose Expose.Play Expose.Device
open scoped Classical
variable {m i j d k w n : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {G : Roads m} {S : Schedule m} {a : Data m}
    {σ : Fin 6 → Fin m} {P Q : Claim m} {f : Gear d m k} {A : Request m}

theorem Covers.sparse (ha : Covers a G S) (hk : Solves f i w (withAll A S Tag.view)) :
    Solves f i (19*m * testFee k + w) A := by
  have e : (Finset.univ : Finset (Fin (19*m))).card = 19*m := by simp
  apply Solves.pay (checkAll Finset.univ (fun i => (read a i).view) ?_) (le_of_eq
    (congrArg (fun n => n * testFee k + w) e))
  apply hk.infer
  intro K _ M h
  refine ⟨h.1,?_⟩
  intro p hp
  obtain ⟨i,rfl⟩ := ha p (Finset.mem_union_right _ hp)
  exact h.2 _ (Finset.mem_univ i)

theorem Covers.travel (ha : Covers a G S) (hi : i < 2*m)
    (hk : Solves f (i+1) w (arrived G P S σ)) :
    Solves f i (movingW f i + w) (prior G P S σ) := by
  have e : 6*i+(Finset.univ : Finset (Fin 6)).card = 6*(i+1) := by simp; omega
  obtain ⟨p,hp⟩ := ha.motion f σ (6*i) Finset.univ (by omega)
  obtain ⟨q,hq⟩ := hk
  refine ⟨p.seq q,?_⟩
  intro K _ _ g h j z a C b u D hs hh
  obtain ⟨u',D',hc,he,ht⟩ := hp hs (Advance.start hh.1.1.1 hh.2 S)
  rw [e] at he hc
  have hy := hq he ⟨_,hh,ht,ht.shift (front_inj hs.alphabet.1 f.wide)⟩
  exact (Yields.seq hc hy).weaken (by unfold movingW; omega)
    (max_le (le_max_left _ _) le_rfl)

theorem Covers.move (ha : Covers a G S) (σ : Fin 6 → Fin m)
    (hi : i < 2*m)
    (hb : ∀ {K : Type} [Field K] {W Z : Cells m K}, P K W →
      Saved S W Z → Shift σ W Z → Q K Z)
    (hk : game f G (i+1) n Q) :
    game f G i (m+n) P := by
  have after : Solves f (i+1) (bill f (i+1) n)
      (withAll (arrived G P S σ) S Tag.view) := by
    apply Solves.infer hk
    intro K _ M e
    obtain ⟨⟨N,hn,hu,ht⟩,he⟩ := e
    have hz := hu.keeps.saved hn.1.1.1.active hu.safe.active hn.1.2 he
    exact ⟨hu.safe,hb hn.1.1.2 hz ht⟩
  apply Solves.pay (ha.sparse (check σ (ha.travel hi (ha.sparse after))))
  have ht := Nat.mul_le_mul_right (testFee k) (show 19*m+1+19*m ≤ m*40 by omega)
  rw [Nat.add_mul,Nat.add_mul,one_mul,mul_assoc m 40] at ht
  have h₁ := f.elapsed_mono (show 6*i ≤ 6*(i+1) by omega)
  have h₂ := f.elapsed_mono (show 6*(i+1) ≤ 12*m by omega)
  unfold bill movingW unitFee
  rw [Nat.add_mul,Nat.mul_add m]
  omega

end Rank2.Audit.Lanes
