import Rank2.UniformDense.Apply

/-! The continuation can implement its own preprocessing, configuration
and support recovery. Its Run supplies the complete cost of this work. -/
set_option autoImplicit false
namespace Rank2.UniformDense
open Audit.Dense Polynomial Synth
variable {n p m w : ℕ} {K : Type} [Field K] [DecidableEq K] {v : Input K n p m}
    {q : Data n p m K → Run (ℕ × Support m)} {full : Bool} {h h' : K → ℕ}

/-- Native entry, including the empty-dimension handler. -/
def launchWith (q : Data n p m K → Run (ℕ × Support m)) (h : K → ℕ)
    (v : Input K n p m) : Run (ℕ × Support m) :=
  tick 7 <| if n=0 ∨ p=0 then emptyMask m
    else pass (native h v) fun z => tick 9 (q (decode z))

theorem launchWith_code (f : Solver n p m) (h : K → ℕ) (v : Input K n p m) :
    launchWith (f.run h) h v = launch f h v := rfl

theorem launchWith_same {q' : Data n p m K → Run (ℕ × Support m)}
    (hq : ∀ x, Same (q x) (q' x)) :
    Same (launchWith q h v) (launchWith q' h' v) := by
  unfold launchWith
  apply Same.tick
  split
  · exact Same.refl _
  exact (native_same v).pass fun y => (hq (decode y)).tick 9

theorem launchWith_ok (hp : Promise 2 (buffers v))
    (hq : ∀ x : Data n p m K, Answers full x (q x) w) :
    Ordered full (buffers v) (launchWith q h v).val ∧
      (launchWith q h v).work ≤ launchW n p m + w := by
  obtain ⟨hx,ht⟩ := native_correct hp
  unfold launchWith
  split
  next he =>
    have h₀ := emptyMask_ok m
    constructor
    · change Ordered full _ (emptyMask m).val
      rw [h₀.1]
      let x := decode (native (fun _ => 0) v).val
      obtain ⟨hr,_,hs⟩ := (Assembly.empty 0 m he full).1 K x
      exact hx.ordered hr fun h => ⟨(hs h).1,(hs h).2,(hs h).1.first_empty he⟩
    change 7+(emptyMask m).work ≤ _
    have := h₀.2.1
    unfold launchW extent
    omega
  next he =>
    have hs := native_same (h:=h) (h':=fun _ => 0) v
    have hv : Represents (buffers v) (decode (native h v).val) := hs.val.symm ▸ hx
    obtain ⟨hr,hw,hq⟩ := hq (decode (native h v).val)
    refine ⟨hv.ordered hr hq,?_⟩
    change 7+((native h v).work+4+(9+(q (decode (native h v).val)).work)) ≤ _
    have ht := hs.work.le.trans ht
    unfold launchW nativeW extent at *
    omega

variable {P : ℕ[X]}

theorem launchWith_peak {v : Input ℚ n p m} {q : Data n p m ℚ → Run (ℕ × Support m)}
    (hp : Promise 2 (buffers v)) (hq : ∀ x : Data n p m ℚ, (q x).peak ≤ P.eval (inputLength x)) :
    (launchWith q bits v).peak ≤ (wrap P).eval (length (buffers v)) := by
  unfold launchWith
  split
  next he => exact (emptyMask_ok m).2.2.trans (Nat.zero_le _)
  next he =>
    obtain ⟨hm,hs⟩ := native_rational hp
    have hu := peak_bound P hs.short
    rw [Audit.Dense.guard,ite_eq_right he] at hu
    exact (max_le_max hm.2.2 (hq _)).trans hu

/-- Optional input staging from the Buffers interface. -/
def fromBuffers (q : Data n p m K → Run (ℕ × Support m)) (h : K → ℕ)
    (a : Buffers n p m K) : Run (ℕ × Support m) :=
  pass (materialize h a) (launchWith q h)

theorem fromBuffers_ok {a : Buffers n p m K} (hp : Promise 2 a)
    (hq : ∀ x : Data n p m K, Answers full x (q x) w) :
    Ordered full a (fromBuffers q h a).val ∧
      (fromBuffers q h a).work ≤ budget n p m + w := by
  let v := materialize h a
  have ht := materialize_ok (g:=none) (b:=0) (a:=a) (fun _ _ _ => le_rfl)
  have hs := materialize_same (h:=h) (h':=height (none : Gauge K)) a
  have he : buffers v.val = a := (congrArg buffers hs.val).trans ht.val
  have hv : v.work ≤ copyW n p m := hs.work.le.trans ht.work
  obtain ⟨hc,hw⟩ := launchWith_ok (h:=h) (v:=v.val) (he.symm ▸ hp) hq
  rw [he] at hc
  refine ⟨hc,?_⟩
  change v.work+4+(launchWith q h v.val).work ≤ _
  unfold copyW launchW budget extent at *
  ring_nf at hv hw ⊢
  omega

theorem fromBuffers_peak {a : Buffers n p m ℚ} {q : Data n p m ℚ → Run (ℕ × Support m)}
    (hp : Promise 2 a) (hq : ∀ x : Data n p m ℚ, (q x).peak ≤ P.eval (inputLength x)) :
    (fromBuffers q bits a).peak ≤ (wrap P).eval (length a) := by
  have ht := materialize_ok (low a)
  rw [height_rational] at ht
  have hh := launchWith_peak (v:=(materialize bits a).val) (ht.val.symm ▸ hp) hq
  rw [ht.val] at hh
  apply max_le _ hh
  apply ht.peak.trans
  simp only [wrap,eval_add,eval_mul,eval_X,eval_ofNat]
  omega

end Rank2.UniformDense
