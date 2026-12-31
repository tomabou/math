import Rank2.Internal.Cap

/-! Soundness of the static bound for the scalar-operation machine. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Run
variable {K : Type} [Field K] [DecidableEq K]
    {A B : Wire} {x : A K} {g : Gauge K} {b : ℕ}

set_option maxHeartbeats 1500000 in
theorem cap_ok (p : Code A B) (h : Low g b A x) :
    Under (A := B) g b (cap p) (p.run (height g) x) := by
  induction p generalizing b with
  | arg =>
    rw [cap,Code.run]
    exact ⟨Nat.zero_le _,Nat.zero_le _,h.mono (by simp)⟩
  | fst =>
    rw [cap,Code.run]
    rw [Low] at h
    exact ⟨Nat.zero_le _,Nat.zero_le _,h.1.mono (by simp)⟩
  | snd =>
    rw [cap,Code.run]
    rw [Low] at h
    exact ⟨Nat.zero_le _,Nat.zero_le _,h.2.mono (by simp)⟩
  | seq p q hp hq =>
    rw [cap,Code.run]
    have h₁ := hp h
    exact h₁.bindHigher (hq h₁.out) (by rw [Nat.add_mul]; omega) (by omega)
  | keep p q hp hq =>
    rw [cap,Code.run]
    have h₁ := hp h
    apply h₁.bindHigher (c := (cap p+1)*(b+1))
    · apply hq
      rw [Low]
      exact ⟨h.mono (by rw [Nat.add_mul]; omega),h₁.out.mono (Nat.mul_le_mul_right _ (by omega))⟩
    · rw [Nat.add_mul,Nat.add_mul]; omega
    · omega
  | pair p q hp hq =>
    rw [cap,Code.run]
    have h₁ := hp h
    have h₂ := hq h
    refine ⟨?_,?_,?_⟩
    · simpa only [bind_work,Run.pure,Nat.add_zero] using Nat.add_le_add h₁.work h₂.work
    · simp only [bind_peak,Run.pure,Nat.max_zero]
      exact max_le (h₁.peak.trans (Nat.mul_le_mul_right _ (by omega)))
        (h₂.peak.trans (Nat.mul_le_mul_right _ (by omega)))
    · rw [Low]
      exact ⟨h₁.out.mono (Nat.mul_le_mul_right _ (by omega)),
        h₂.out.mono (Nat.mul_le_mul_right _ (by omega))⟩
  | lit a =>
    rw [cap,Code.run]
    have hv : height g (if a then 1 else 0) ≤ 2 := by
      cases a
      · exact (Fits.zero (b := 0) (d := 1) g one_ne_zero (ValidScale.one _)).height_le
      · exact (Fits.one (b := 0) (d := 1) g one_ne_zero (ValidScale.one _)).height_le
    have hh := hv.trans (by omega : 2 ≤ 2*(b+1))
    exact ⟨by change 1 ≤ 2; decide,hh,hh⟩
  | op o p q hp hq =>
    rw [cap,Code.run]
    have h₁ := hp h
    have h₂ := hq h
    have he := height_op (b := cap p*(b+1)) (c := cap q*(b+1)) (g := g)
      (x := (p.run (height g) x).val) (y := (q.run (height g) x).val) o h₁.out h₂.out
    have hv := he.trans (by rw [Nat.add_mul,Nat.add_mul]; omega :
      cap p * (b + 1) + cap q * (b + 1) + 3 ≤ (cap p+cap q+3)*(b+1))
    apply h₁.combine h₂
    · change o.cost ≤ 3; cases o <;> decide
    · exact hv
    · exact hv
  | isZero p hp | toNat p hp =>
    rw [cap,Code.run]
    apply (hp h).bind_arg
    · exact le_rfl
    · exact Nat.zero_le _
    · trivial
  | flag _ | number _ | addr _ =>
    rw [cap,Code.run]
    exact ⟨le_rfl,Nat.zero_le _,trivial⟩
  | cond t p q ht hp hq =>
    rw [cap,Code.run,Nat.add_assoc]
    apply (ht h).bind
    apply Under.bind (A := UnitW) (R := Run.step ())
    · exact ⟨le_rfl,Nat.zero_le _,trivial⟩
    · split
      · exact (hp h).mono (by omega)
      · exact (hq h).mono (by omega)
  | plus p q hp hq | minus p q hp hq | le p q hp hq =>
    rw [cap,Code.run]
    apply (hp h).combine (hq h)
    · exact le_rfl
    · exact Nat.zero_le _
    · trivial
  | bounded p _ hp =>
    rw [cap,Code.run]
    apply (hp h).bind_arg
    · exact le_rfl
    · exact Nat.zero_le _
    · trivial
  | read p i hp hi =>
    rw [cap,Code.run]
    apply (hp h).combine (hi h)
    · exact le_rfl
    · exact Nat.zero_le _
    · have hu := (hp h).out
      rw [Low] at hu
      exact (hu _).mono (Nat.mul_le_mul_right _ (by omega))
  | write p i q hp hi hq =>
    rw [cap,Code.run]
    apply (hp h).combine3 (hi h) (hq h)
    · exact le_rfl
    · exact Nat.zero_le _
    · have hu := (hp h).out
      rw [Low] at hu ⊢
      intro j
      simp only [Run.step,Function.update_apply]
      split
      · exact (hq h).out.mono (Nat.mul_le_mul_right _ (by omega))
      · exact (hu _).mono (Nat.mul_le_mul_right _ (by omega))
  | tab f ih =>
    rw [cap,Code.run]
    have he (i) : cap (f i) ≤ ∑ j, (cap (f j)+2) :=
      le_trans (Nat.le_add_right ..) (Finset.single_le_sum (f := fun j => cap (f j)+2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    refine ⟨Finset.sum_le_sum (fun i _ => Nat.add_le_add_right (ih i h).work _),?_,?_⟩
    · exact Finset.sup_le (fun i _ => (ih i h).peak.trans (Nat.mul_le_mul_right _ (he i)))
    · rw [Low]
      exact fun i => (ih i h).out.mono (Nat.mul_le_mul_right _ (he i))

theorem cap_meets (p : Code A B) (h : Low g b A x) :
    Meets (p.run (height g) x) (val p x) (cap p) (cap p*(b+1)) :=
  (cap_ok p h).meets

end Rank2.Internal
