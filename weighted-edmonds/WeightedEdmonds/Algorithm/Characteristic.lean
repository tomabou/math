import WeightedEdmonds.Algorithm.Diagonal
import WeightedEdmonds.Model.Extension
import WeightedEdmonds.Tables.Equations

/-!
A field-independent program can dispatch the finitely many exceptional
small characteristics at constant cost.  The test itself uses only the
two machine constants and addition in the physical field.
-/
noncomputable section
namespace Cost.Transport
open scoped Classical
open RCost Integral WScaling.Polynomial
variable {K : Type} [Field K]

def Correct {d : ℕ} (p : Prog) (c t : ℕ) (x : Raw d K) : Prop :=
  ∃ z : Option ℤ,
    (p.run (fun _ => 0) x.encode).out = output K z ∧
    Degree (weightedPencil x.C x.A x.w).det z ∧
    (p.run (fun _ => 0) x.encode).time ≤ (x.size + 2)^c ∧
    (p.run (fun _ => 0) x.encode).peak ≤ (x.size + 2)^t

theorem plain_bits {d : ℕ} (x : Raw d K) : x.bits (fun _ => 0) = x.size := by
  simp [Raw.bits,Raw.peak,Raw.span]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => le_rfl)

def repeatOne : ℕ → Prog
  | 0 => .atom .zeroK
  | n+1 => .seq (.pair (repeatOne n) (.atom .oneK)) (.atom .addK)

theorem repeatOne_run (n : ℕ) (x : Val K) :
    (repeatOne n).run (fun _ => 0) x = ⟨.fld (n : K),1+6*n,0⟩ := by
  induction n with
  | zero => simp [repeatOne,Prog.run,Op.apply,Op.steps,Val.height]
  | succ n ih =>
    simp only [repeatOne,Prog.run,ih,Prog.both,Prog.series,Op.apply,Op.steps,
      Val.height,Val.asK,Val.fst,Val.snd,Nat.cast_succ,max_self]
    congr 1

def testChar (n : ℕ) : Prog := .seq (repeatOne n) (.atom .isZero)

theorem testChar_run (n : ℕ) (x : Val K) :
    (testChar n).run (fun _ => 0) x = ⟨.flag ((n:K) = 0),2+6*n,1⟩ := by
  rw [testChar,Prog.run,repeatOne_run]
  simp only [Prog.series,Prog.run,Op.apply,Op.steps,Val.asK,Val.flag]
  split <;> simp [Val.height,nb] <;> omega

theorem branch_run (n : ℕ) (p q : Prog) (x : Val K) :
    (Prog.cond (testChar n) p q).run (fun _ => 0) x =
      let a := if (n:K) = 0 then p.run (fun _ => 0) x else q.run (fun _ => 0) x
      ⟨a.out,2+6*n+a.time+1,max 1 a.peak⟩ := by
  rw [Prog.run,testChar_run]
  by_cases hn : (n:K) = 0 <;> simp [Prog.branch,Val.asN,Val.flag,hn]

theorem large_step {n : ℕ} (h : large K n) (hz : ((n+1:ℕ):K) = 0) :
    ringChar K = n+1 := by
  have hd := (CharP.cast_eq_zero_iff K (ringChar K) _).mp hz
  rcases h with h0|h1
  · rw [h0,zero_dvd_iff] at hd
    omega
  · exact le_antisymm (Nat.le_of_dvd (by omega) hd) h1

theorem large_next {n : ℕ} (h : large K n) (hz : ((n+1:ℕ):K) ≠ 0) :
    large K (n+1) := by
  apply h.imp_right
  intro h1
  have hn : ringChar K ≠ n+1 := by
    intro he
    apply hz
    rw [CharP.cast_eq_zero_iff K (ringChar K),he]
  omega

end Cost.Transport

end

/-! Finite characteristic dispatcher, with explicit charged overhead. -/
noncomputable section
namespace Cost.Transport
open RCost Integral
variable {K : Type} [Field K] {d : ℕ}

theorem add_steps (b c n : ℕ) : (b+2)^c + n ≤ (b+2)^(c+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (b+2)^(c+n) := by positivity
    rw [← Nat.add_assoc,← Nat.add_assoc,pow_succ,Nat.mul_add]
    omega

theorem correct_mono {p : Prog} {x : Raw d K} {c t c' t' : ℕ} (h : Correct p c t x)
    (hc : c ≤ c') (ht : t ≤ t') : Correct p c' t' x := by
  obtain ⟨z,hz,hd,hm,hb⟩ := h
  exact ⟨z,hz,hd,hm.trans (Nat.pow_le_pow_right (by omega) hc),
    hb.trans (Nat.pow_le_pow_right (by omega) ht)⟩

theorem correct_cond {p q : Prog} {x : Raw d K} {c t : ℕ} (n : ℕ)
    (hp : (n : K) = 0 → Correct p c t x)
    (hq : (n : K) ≠ 0 → Correct q c t x) :
    Correct (.cond (testChar n) p q) (c+(3+6*n)) t x := by
  have hi (a : ℕ) (ha : a ≤ (x.size+2)^c) :
      2+6*n+a+1 ≤ (x.size+2)^(c+(3+6*n)) :=
    le_trans (by omega) (add_steps _ _ _)
  have hp' : 1 ≤ (x.size+2)^t := Nat.one_le_pow _ _ (by omega)
  simp only [Correct,branch_run]
  by_cases h : (n:K) = 0
  · simp only [if_pos h]
    obtain ⟨z,hz,hd,hm,hb⟩ := hp h
    exact ⟨z,hz,hd,hi _ hm,max_le hp' hb⟩
  · simp only [if_neg h]
    obtain ⟨z,hz,hd,hm,hb⟩ := hq h
    exact ⟨z,hz,hd,hi _ hm,max_le hp' hb⟩

end Cost.Transport

end

/-!
# Height-preserving dispatch on finitely many exceptional characteristics

The same syntax is interpreted over every field. On the rational run
each characteristic test follows its nonzero branch. The test itself
builds only the successive integer constants up to its fixed bound.
-/

noncomputable section
namespace Cost.Transport
open RCost Integral
open scoped Classical

def RatPeak {d : ℕ} (p : Prog) (t : ℕ) (x : Raw d ℚ) :=
  (p.run Rational.height x.encode).peak ≤ (x.bits Rational.height + 2)^t

def Shared (d : ℕ) : Prop :=
  ∃ (p : Prog) (c t : ℕ), (∀ (K : Type) [Field K], ∀ x : Raw d K, Correct p c t x) ∧
    ∀ x : Raw d ℚ, RatPeak p t x

def SharedAbove (d r : ℕ) : Prop :=
  ∃ (p : Prog) (c t : ℕ),
    (∀ (K : Type) [Field K], large K r → ∀ x : Raw d K, Correct p c t x) ∧
    ∀ x : Raw d ℚ, RatPeak p t x

theorem char_count (n : ℕ) (x : Val ℚ) :
    ((repeatOne n).run Rational.height x).out = .fld (n : ℚ) ∧
    ((repeatOne n).run Rational.height x).peak ≤ n+2 := by
  induction n with
  | zero =>
    simp only [repeatOne,Prog.run,Op.apply,Val.height,Nat.cast_zero]
    exact ⟨trivial,Rational.height_zero⟩
  | succ n ih =>
    simp only [repeatOne,Prog.run,Prog.series,Prog.both,Op.apply,Val.height,Val.fst,Val.snd,
      Val.asK,ih.1,Nat.cast_succ]
    refine ⟨trivial,max_le (max_le (ih.2.trans (by omega))
      (Rational.height_one.trans (by omega))) ?_⟩
    simpa only [Nat.cast_succ] using Rational.height_grid (n+1)

theorem char_bound (n : ℕ) (x : Val ℚ) :
    ((testChar (n+1)).run Rational.height x).out = .nat 0 ∧
    ((testChar (n+1)).run Rational.height x).peak ≤ n+3 := by
  have h := char_count (n+1) x
  have hn : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [testChar,Prog.run]
  simp only [Prog.series,Prog.run,Op.apply,h.1,Val.asK,Val.flag,if_neg hn,Val.height]
  exact ⟨trivial,max_le h.2 (by simp [nb])⟩

variable {d r : ℕ}

theorem rat_cond {p q : Prog} {t : ℕ} {x : Raw d ℚ} (n : ℕ) (hq : RatPeak q t x) :
    RatPeak (.cond (testChar (n+1)) p q) (t+(n+3)) x := by
  have h := char_bound n x.encode
  unfold RatPeak at *
  rw [Prog.run,Prog.branch]
  simp only [h.1,Val.asN,if_true]
  exact (max_le (h.2.trans (Nat.le_add_left _ _)) (hq.trans (Nat.le_add_right _ _))).trans
    (add_steps _ _ _)

def ExactClass (d : ℕ) :=
  ∀ r : ℕ, ∃ (p : Prog) (c t : ℕ), ∀ (K : Type) [Field K], ringChar K = r →
    ∀ x : Raw d K, Correct p c t x

theorem shared_extend (exception : ExactClass d) (ha : SharedAbove d (r+1)) : SharedAbove d r := by
  obtain ⟨p,c,t,hp⟩ := exception (r+1)
  obtain ⟨q,c',t',hq,hQ⟩ := ha
  refine ⟨.cond (testChar (r+1)) p q,max c c'+(3+6*(r+1)),max t (t'+(r+3)),?_,?_⟩
  · intro K _ hr x
    exact correct_cond _ (fun hz => correct_mono (hp K (large_step hr hz) x)
      (le_max_left ..) (le_max_left ..)) (fun hz => correct_mono
        (hq K (large_next hr hz) x) (le_max_right ..)
        ((Nat.le_add_right ..).trans (le_max_right ..)))
  intro x
  exact (rat_cond (p := p) r (hQ x)).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))

theorem shared_dispatch (exception : ExactClass d) (ha : SharedAbove d r) : Shared d := by
  induction r with
  | zero =>
    obtain ⟨p,c,t,hp,hq⟩ := ha
    exact ⟨p,c,t,fun K _ => hp K (Nat.eq_zero_or_pos _),hq⟩
  | succ r ih => exact ih (shared_extend exception ha)

end Cost.Transport

end
