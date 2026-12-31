import Rank2.Merge.Pair

/-! A table of arbitrary length with denominator conditions only. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}

def bare (a : Base s c K) : Chart s c 0 0 K :=
  (a,fun _ => 0,(0 : Matrix (Slot 0 0) (Block s c) K), (0 : Matrix (Block s c) (Slot 0 0) K))

theorem bare_good {a : Base s c K} (ha : Bounded g h a) : Good g h (bare a) := by
  refine ⟨ha,fun i => Fin.elim0 i.1,fun i _ => Fin.elim0 i.1,fun _ j => Fin.elim0 j.1,?_⟩
  simp [Nonzero,ordered]

def attach (s c : ℕ) : Code (Base s c) (Chart s c 0 0) :=
  .pair .arg (.pair (.tab fun _ => .lit false)
    (.pair (.matrix fun _ _ => .lit false) (.matrix fun _ _ => .lit false)))

theorem attach_ok [DecidableEq K] (g : Gauge K) (a : Base s c K) :
    Meets ((attach s c).run (height g) a) (bare a) (s*c*2) 0 := by
  let W := Base s c
  have h₀ : Meets ((Code.arg : Code W W).run (height g) a) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((Code.tab fun _ : Slot 0 0 => .lit false : Code W _).run (height g) a)
      (bare a).2.1 0 0 := by
    have hx := Code.tab_meets (fun i : Slot 0 0 =>
      (show Meets ((.lit false : Code W Scalar).run (height g) a)
        ((bare a).2.1 i) 0 0 from Fin.elim0 i.1))
    simpa only [card_slots,Nat.zero_mul] using hx
  have h₂ : Reads g (.matrix fun _ _ => .lit false : Code W _) a
      (0 : Matrix (Slot 0 0) (Block s c) K) 0 0 := by
    refine Reads.weaken (matrix_meets (w:=0) (H:=0) (fun i j => Fin.elim0 i.1)) ?_ le_rfl
    simp [matCost]
  have h₃ : Reads g (.matrix fun _ _ => .lit false : Code W _) a
      (0 : Matrix (Block s c) (Slot 0 0) K) (s*c*2) 0 := by
    refine Reads.weaken (matrix_meets (w:=0) (H:=0) (fun i j => Fin.elim0 j.1)) ?_ le_rfl
    simp [matCost,Block]
  exact (pair_meets h₀ (pair_meets h₁ (pair_meets h₂ h₃))).weaken (by omega) le_rfl

abbrev Collection (d s c u : ℕ) := Both (Point d) (Table (Fin u) (Base s c))

def wrap (d s c u : ℕ) : Code (Collection d s c u) (Input d u s c 0 0) :=
  .pair .fst (.tab fun i => .seq (atIdx .snd i) (attach s c))

theorem wrap_ok [DecidableEq K] (g : Gauge K) (z : Fin d → K) (a : Fin u → Base s c K) :
    Meets ((wrap d s c u).run (height g) (z,a)) (z,fun i => bare (a i))
      (u*(2+s*c*2+2)) 0 := by
  let W := Collection d s c u
  have h₀ : Meets ((Code.fst : Code W _).run (height g) (z,a)) z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((Code.snd : Code W _).run (height g) (z,a)) a 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hl := pair_meets h₀ (Code.tab_meets fun i => seq_meets (atIdx_meets i h₁) (attach_ok g (a i)))
  rw [Fintype.card_fin,zero_add] at hl
  exact hl

theorem many (c : ℕ) (hε : 0 < ε) : ManySpeed c ε := by
  obtain ⟨l,D,P,hD,hg⟩ := gather c 0 (by linarith : 0 < ε/2)
  refine ⟨l,4+2*c+D,P.comp (X+C 1),by positivity,?_⟩
  intro d s u hd
  have hi : l*space u 0 ≤ d := by simpa [space,width] using hd
  obtain ⟨p,w,hp,hw⟩ := hg d u s 0 (width s) hi le_rfl (by unfold width; omega)
  refine ⟨(wrap d s c u).seq p,u*(2+s*c*2+2)+w,?_,?_⟩
  · intro K _ _ g b h z a hz ha
    obtain ⟨y,hy,hz',hh⟩ := hp K g b h z _ hz (fun i => bare_good (ha i))
    refine ⟨y,(seq_meets (wrap_ok g z a) hy).weaken le_rfl ?_,hz',fun i => (hh i).1⟩
    rw [eval_comp,eval_add,eval_X,eval_C,Nat.zero_max]
    exact eval_mono P (by unfold width; omega)
  · have hu : 0 < width u := by unfold width; omega
    have hs : 0 < width s := by unfold width; omega
    have hu' : (1:ℝ) ≤ width u := by exact_mod_cast hu
    have h₁ := Real.rpow_le_rpow_of_exponent_le hu' (by linarith : 1+ε/2 ≤ 1+ε)
    have hs' : (0:ℝ) < width s := by exact_mod_cast hs
    rw [Real.mul_rpow (by positivity) (by positivity),← mul_assoc D] at hw
    have hx : (w:ℝ) ≤ D*(width u:ℝ)^(1+ε)*(width s:ℝ)^(9/4+ε) := by
      rw [mul_assoc,← Real.rpow_add hs',show 1+ε/2+(5/4+ε/2) = 9/4+ε by ring] at hw
      exact hw.trans (by gcongr)
    have h₂ := Fast.growing (by linarith : (1:ℝ) ≤ 1+ε) hu
    have h₃ := Fast.growing (by linarith : (1:ℝ) ≤ 9/4+ε) hs
    have h₄ : (u:ℝ) ≤ (width u:ℝ)^(1+ε) :=
      (show (u:ℝ) ≤ width u by exact_mod_cast (show u ≤ width u by unfold width; omega)).trans h₂
    have h₅ : (s:ℝ) ≤ (width s:ℝ)^(9/4+ε) :=
      (show (s:ℝ) ≤ width s by exact_mod_cast (show s ≤ width s by unfold width; omega)).trans h₃
    have h₆ : (1:ℝ) ≤ (width s:ℝ)^(9/4+ε) :=
      (show (1:ℝ) ≤ width s by exact_mod_cast hs).trans h₃
    push_cast
    have h₇ := mul_le_mul h₄ h₅ (by positivity) (by positivity)
    have h₈ := mul_le_mul h₄ h₆ (by positivity) (by positivity)
    linarith only [hx,h₈,mul_le_mul_of_nonneg_right h₇ (Nat.cast_nonneg (α:=ℝ) c)]

end Rank2.Merge
