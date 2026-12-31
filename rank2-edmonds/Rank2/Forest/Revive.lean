import Rank2.Forest.Record
import Rank2.Forest.Mix
import Rank2.Forest.Ratio

/-!
# The moving input row of an interval record

The old common input vector is kept as a separate linear combination of
the current right terminal. It need not remain nonzero on every block.
Rank one of the current candidate still forces the required annihilation.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {I H J K : Type} [Field K] {D T A B : Support m}
    {u v : Fin m} {C : Mid m K} {b : Right m K} {R : Matrix (Line m) J K}
    {p i q : Line m}

def detector (b : Right m K) (p i : Line m) :=
  covSpike i (b p ()) - covSpike p (b i ())

theorem detector_mem (b : Right m K) (hp : B p.1 = true) (hi : B i.1 = true) :
    detector b p i * mask B K = detector b p i := by
  rw [detector,Matrix.sub_mul,covSpike_mask hp,covSpike_mask hi]

theorem detector_apply (b : Right m K) (p i : Line m)
    (M : Matrix (Line m) J K) (j : J) :
    (detector b p i * M) () j = Space.residual b p M i j := by
  rw [Space.residual_apply,detector,Matrix.sub_mul,Matrix.sub_apply,covSpike_mul,covSpike_mul]

theorem detector_kill {d : Right m K} (h : Coherent B b d)
    (hp : B p.1 = true) (hi : B i.1 = true) : detector d p i * b = 0 := by
  obtain ⟨x,hx⟩ := h
  have he (r : Line m) (hr : B r.1 = true) : d r () = x * b r () :=
    congrArg (fun z : Vec K => z r.2 ()) (hx r.1 hr)
  ext ⟨⟩ ⟨⟩
  rw [detector_apply,Space.residual_apply,he i hi,he p hp,Matrix.zero_apply]
  ring

variable [Fintype H] {F : Atlas m H}

theorem Atlas.Valid.exterior_entry (h : F.Valid C b R)
    (j : F.Chosen) (i q : Line m) :
    F.exteriorTable C b j i q =
    if F.set j i.1 && ! F.set j q.1 then
      (b (F.inPivot j) ())⁻¹ * Space.residual b (F.inPivot j) (C*F.Q C b) i q else 0 := by
  let w := F.inPivot j
  have hn : b w () ≠ 0 := (h.input j).2
  rw [exteriorTable,Matrix.mul_sub _ 1,Matrix.mul_one,Matrix.sub_apply,mul_mask]
  change ((mask (F.set j) K - (mask (F.set j) K * b) * covSpike w (b w ())⁻¹) *
    C * F.Q C b) i q - (if F.set j q.1 then _ else _) = _
  by_cases hq : F.set j q.1 = true
  · rw [ite_eq_left hq]
    simp [hq,Atlas.pieces,canonical,Candidate.input,w]
  rw [ite_eq_right hq,sub_zero,Matrix.mul_assoc,Matrix.sub_mul,
    Matrix.mul_assoc (mask (F.set j) K * b),Matrix.sub_apply,mask_mul,mul_unit,mask_mul,
    covSpike_mul]
  cases hi : F.set j i.1
  · simp
  · simp only [Bool.true_and,↓reduceIte,Bool.not_eq_true',Space.residual_apply]
    have hq' : F.set j q.1 = false := by simpa using hq
    rw [ite_eq_left hq']
    change _ - _ = (b w ())⁻¹ * (b w () * _ - _ * _)
    rw [mul_sub,← mul_assoc (b w ())⁻¹,inv_mul_cancel₀ hn,one_mul]
    unfold w
    ring
theorem Atlas.Valid.initial_record (h : F.Valid C b R) {r : H}
    (hq : F.set r q.1 = true)
    (he : Space.residual b p (C * F.Q C b) i q ≠ 0) :
    ∃ u v, Record F.active (F.set r) (detector b p i * C) C b R u v := by
  apply h.record hq
  rw [Matrix.mul_assoc,detector_apply]
  exact he

variable [Fintype J] {w y : Matrix J Unit K} {t : Fin m → K} {d : ℕ} {grid : Fin d → K}

theorem Record.revive (h : Record D T (detector (R*w) p i * C) C (R*w) R u v)
    (hd : Apart T B) (hp : B p.1 = true) (hi : B i.1 = true)
    {U : Tree B} (ho : U.Oriented C (R*y)) (hl : Live D (R*y)) (hs : Inside B D)
    (hline : OnLine B (R*y) (actual R))
    (hself : ∀ r, B r = true → ¬Witness C (actual R) r r)
    (hg : Function.Injective grid) (hsize : 5 ≤ d) :
    ∃ i j, D i = true ∧ D j = true ∧
      ∃ z : Matrix J Unit K, ∃ l : Fin d, Trigger U (R*(y + grid l • z)) C i j t := by
  obtain ⟨i,j,hi',hj',z,hz⟩ := h.witness (t := t) hd
  exact ⟨i,j,hi',hj',z,prepare_trigger hg hsize (fun _ hm => hl _ (hs _ hm)) ho
    (hl i hi') (hl j hj') (detector_mem _ hp hi) (detector_kill (hline.coherent w) hp hi)
    hline hself hz⟩

end Rank2.Forest
