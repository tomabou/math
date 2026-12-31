import Rank2.Extension.Dispatch

/-!
# Removing the alphabet input

Every compressed-instance procedure which needs d distinct scalars becomes
a closed program on the compressed arrays. The correctness statement compares
the output, time and height of the very same execution to an execution in
one extension with a valid alphabet. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {w : ℕ} {k : Kernels I}
  {A B C : Wire}
open Matrix Code

variable {d m D : ℕ}

def overhead (m d : ℕ) := alphaW d + (4*d + loadW m d (logarithm d))

def Simulated (P : Procedure d m) (Q : Standalone m) (D : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (B : Basic m K),
    ∃ (L : Type) (_ : Field L) (_ : DecidableEq L) (f : K →+* L)
      (g' : Gauge L) (z : Fin d → L),
      (∀ x, height g' (f x) ≤ height g x) ∧ Stage.Alphabet g' (alphaH d) z ∧
      let t := P.run (height g') (z,(B.map f).buf)
      Meets (Q.run (height g) B.buf) t.val (overhead m d+factor D d*t.work)
        (max (alphaH d) t.peak)

def install (P : Procedure d m) (Q : Fin d → Procedure d m) : Standalone m :=
  (.pair (alphabet d) Code.arg : Code (Buf m) _).seq
    (dispatch P Q (List.finRange d))

theorem install_ok {P : Procedure d m} {Q : Fin d → Procedure d m}
    (hb : ∀ i : Fin d, i.val.Prime →
      Branch i.val P (Q i) (loadW m d (logarithm d)) (factor D d)) :
    Simulated P (install P Q) D := by
  intro K _ _ g B
  obtain ⟨ha,hz⟩ := alphabet_meets (A := Buf m) B.buf g d
  have h₀ : Meets ((Code.arg : Code (Buf m) _).run (height g) B.buf) B.buf 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨q,hq,hq'⟩ := dispatched P Q g B (List.finRange d)
  have hr := seq_meets (pair_meets ha h₀) hq
  rw [List.length_finRange,add_zero,Nat.max_zero] at hr
  rcases hq' with ⟨he,hn⟩|⟨i,_,hp,he,hzero⟩
  · subst q
    have hl : Large K d := fun j => hn j (List.mem_finRange j)
    refine ⟨K,inferInstance,inferInstance,RingHom.id K,g,residues d K,fun _ => le_rfl,
      ⟨large_iff.mp hl,hz⟩,?_⟩
    let t := P.run (height g) (residues d K,B.buf)
    have hc : 1 ≤ factor D d := by unfold factor; omega
    have hw : t.work ≤ factor D d*t.work := Nat.le_mul_of_pos_left _ hc
    have hw' : alphaW d + (4*d + t.work) ≤ overhead m d + factor D d*t.work := by
      unfold overhead
      omega
    exact hr.weaken hw' le_rfl
  · subst q
    have hg : g = none := by
      cases g with
      | some f => exact (large_gauge f i hp hzero).elim
      | none => rfl
    subst g
    have _ : CharP K i.val := (CharP.charP_iff_prime_eq_zero hp).mpr hzero
    let L := AlgebraicClosure K
    let f := algebraMap K L
    let _ : DecidableEq L := Classical.decEq _
    obtain ⟨z,hi,hv,hw⟩ := hb i hp K L f B
    refine ⟨L,inferInstance,inferInstance,f,none,z,fun _ => le_rfl,
      ⟨hi,fun _ => Nat.zero_le _⟩,?_⟩
    let x : Request d m K := (residues d K,B.buf)
    let t := exec P (z,(B.map f).buf)
    change Meets _ (exec (Q i) x).val (alphaW d + (4*d+(exec (Q i) x).work))
      (max (alphaH d) (exec (Q i) x).peak) at hr
    rw [hv,exec_zero] at hr
    have hw' : alphaW d + (4*d+(exec (Q i) x).work) ≤
        overhead m d + factor D d*t.work := by
      change (exec (Q i) x).work ≤ loadW m d (logarithm d) + factor D d*t.work at hw
      unfold overhead
      omega
    exact hr.weaken hw' (max_le_max le_rfl (Nat.zero_le _))

theorem synthesize : ∃ D : ℕ, ∀ (d m : ℕ) (P : Procedure d m),
    ∃ Q : Standalone m, Simulated P Q D := by
  obtain ⟨D,hD⟩ := available
  refine ⟨D,fun d m P => ?_⟩
  obtain ⟨Q,hQ⟩ := branches hD P
  exact ⟨_,install_ok hQ⟩

end Rank2.Extension
