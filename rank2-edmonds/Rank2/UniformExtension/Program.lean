import Rank2.UniformExtension.Compatibility

/-! The compressed-procedure bridge. The inputs are the supplied source
and translated programs. One invocation includes the actual characteristic
scan, construction and materialization of the selected alphabet, and the
entire library of emitted scalar gates for one universal translation. -/
set_option autoImplicit false
namespace Rank2.UniformExtension
open Extension Run
variable {d m C c : ℕ} {K : Type} [Field K] [DecidableEq K]

def execute (P : Procedure d m) (Q : Side d m (width d))
    (h : K → ℕ) (x : Buf m K) : Run (Reply m K) :=
  let a := launch K d
  match a.val with
  | .basic z =>
    let r := P.run h (z.get,x)
    ⟨r.val,a.work+8+r.work,r.peak⟩
  | .tower z =>
    let r := Q.run h (fun i => UniformMM.graph (z.get i),x)
    ⟨r.val,a.work+8+(panels (width d)).emission+r.work,r.peak⟩

def allowance (C d m t : ℕ) :=
  C*((d+1)+(m+1)^2+t)*logarithm d^3

theorem interval (d m t C : ℕ) :
    launchTime d + 8 + readyCost m (width d) + t +
      C*width d^3*(t+1) ≤ allowance (23000+8*C) d m t := by
  have hi : width d ≤ 2*logarithm d := (stages_ok d).2
  calc
    _ ≤ launchTime d + 8 + readyCost m (2*logarithm d) + t +
        C*(2*logarithm d)^3*(t+1) := by
      unfold readyCost gridW cellW Code.matCost
      gcongr
    _ ≤ _ := by
      unfold launchTime readyCost gridW cellW Code.matCost allowance logarithm
      ring_nf
      omega

theorem basic_values {z : Vector K d} (h : (launch K d).val = .basic z) :
    z.get = residues d K := by
  unfold launch at h
  dsimp only at h
  split at h
  · cases h
    exact funext saved_val
  contradiction

theorem special_gauge {z : Cells d (width d) K}
    (h : (launch K d).val = .tower z) (g : Gauge K) : g = none := by
  cases g with
  | none => rfl
  | some f =>
    unfold launch at h
    dsimp only at h
    split at h
    · contradiction
    next he =>
      obtain ⟨hp,hpr,hc⟩ := small_char he
      exact (large_gauge f ⟨_,hp⟩ hpr (CharP.cast_eq_zero K _)).elim

/-- All field values visited by detect are 0,…,d and hence obey this
bound, including the last cursor value (which need not be stored).
A tower is never entered on inputs admitting a rational gauge. -/
theorem scan_peak (g : Gauge K) (i : ℕ) (hi : i ≤ d) :
    height g (detect K i).val.current ≤ alphaH d := by
  rw [detect_current]
  exact (binary_computes (A:=Scalar) (K:=K) (0:K) g
    (hi.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d))).2.height_le

/-- Include the warm-up peak in the observational instrument. Each
cursor value was stored in the residue table or is the final cursor.
The supremum is only an observation, as with Run.tab. -/
def observed (h : K → ℕ) (d : ℕ) :=
  let a := (detect K d).val
  max (h a.current) (Finset.univ.sup fun i => h (a.saved.get i))

theorem observed_bound (g : Gauge K) (d : ℕ) :
    observed (height g) d ≤ alphaH d := by
  refine max_le (scan_peak g d le_rfl) (Finset.sup_le ?_)
  intro i _
  rw [saved_val,←detect_current]
  exact scan_peak g i.val i.isLt.le

def display (P : Procedure d m) (Q : Side d m (width d))
    (h : K → ℕ) (x : Buf m K) : Run (Reply m K) :=
  let r := execute P Q h x
  ⟨r.val,r.work,max (observed h d) r.peak⟩

def Coupled (C : ℕ) (P : Procedure d m) (Q : Side d m (width d)) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (B : Basic m K),
    ∃ (L : Type) (_ : Field L) (_ : DecidableEq L) (f : K →+* L)
      (g' : Gauge L) (z : Fin d → L),
      (∀ x, height g' (f x) ≤ height g x) ∧ Stage.Alphabet g' (alphaH d) z ∧
      let t := P.run (height g') (z,(B.map f).buf)
      Meets (display P Q (height g) B.buf) t.val (allowance C d m t.work)
        (max (alphaH d) t.peak)

theorem paired {P : Procedure d m} {Q : Side d m (width d)}
    (h : ForAllSymbols P Q c)
    (hc : (panels (width d)).emission+c ≤ C*width d^3) :
    Coupled (23000+8*C) P Q := by
  intro K _ _ g B
  have hw := startup K d
  have hz := (launched K d).1
  cases he : (launch K d).val with
  | basic z =>
    rw [he] at hz
    have hr := basic_values he
    have ht := (alphabet_meets B.buf g d).2
    refine ⟨K,inferInstance,inferInstance,RingHom.id K,g,z.get,fun _ => le_rfl,
      ⟨hz,by rw [hr];exact ht⟩,?_⟩
    let t := P.run (height g) (z.get,B.buf)
    unfold display execute
    dsimp only
    rw [he]
    exact ⟨rfl,(show (launch K d).work+8+t.work ≤ _ from
      (show _ ≤ launchTime d + 8 + readyCost m (width d) + t.work +
        C*width d^3*(t.work+1) by omega).trans (interval ..)),max_le_max (observed_bound g d) le_rfl⟩
  | tower z =>
    rw [he] at hz
    have hg := special_gauge he g
    subst g
    let L := AlgebraicClosure K
    let _ : DecidableEq L := Classical.decEq _
    let f := algebraMap K L
    obtain ⟨t,hi,hq⟩ := h K L f B z hz
    refine ⟨L,inferInstance,inferInstance,f,none,t,fun _ => le_rfl,
      ⟨hi,fun _ => Nat.zero_le _⟩,?_⟩
    let r := exec P (t,(B.map f).buf)
    let y : Both (encode (Fin (width d)) (Point d)) (Buf m) K :=
      (fun i => UniformMM.graph (z.get i),B.buf)
    unfold display execute
    dsimp only
    rw [he]
    refine ⟨hq.1,?_,?_⟩
    · change (launch K d).work+8+(panels (width d)).emission+(exec Q y).work ≤
        allowance (23000+8*C) d m r.work
      have hb : (exec Q y).work ≤ readyCost m (width d)+c*r.work := hq.2
      have hh := Nat.mul_le_mul_right r.work hc
      apply le_trans _ (interval ..)
      rw [Nat.mul_succ]
      rw [Nat.add_mul] at hh
      omega
    · refine max_le_max (observed_bound none d) ?_
      change (exec Q y).peak ≤ _
      rw [exec_zero]
      exact Nat.zero_le _

theorem compatible :
    ∃ C, ∀ (d m : ℕ) (P : Procedure d m), ∃ Q, Coupled C P Q := by
  obtain ⟨C,h⟩ := packed
  refine ⟨23000+8*C,?_⟩
  intro d m P
  have hn : 0 < width d := degree_pos _
  obtain ⟨t,hc,ht⟩ := h (width d) hn
  obtain ⟨Q,hQ⟩ := side_code P hn ht
  exact ⟨Q,paired hQ hc⟩


end Rank2.UniformExtension
