import Rank2.Forest.PrimalDispatch

/-! Closing the alphabet argument and keeping the execution bound,
including the cost of the certificate itself. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Extension Pencil Code Run Polynomial

variable {S : ResultLaw} {n p m d k w D b : ℕ} {K : Type} [Field K] [DecidableEq K]
    {P : Worker d n p m} {H : ℕ → ℕ} {a : Data n p m K} {g : Gauge K}
    {Q : Fin d → Compose d n p m (logarithm d)}

def install (P : Worker d n p m) (Q : Fin d → Compose d n p m (logarithm d)) :
    Proc n p m (logarithm d) :=
  (.pair (alphabet d) Code.arg : Code (Data n p m) _).seq
    (chooseBranch (P.seq (direct n p m (logarithm d))) Q (List.finRange d))

def installW (D d n p m w : ℕ) :=
  alphaW d + (4*d + (directW m (logarithm d) + smallW D d n p m w))

def installH (H : ℕ → ℕ) (d b : ℕ) :=
  alphaH d + H (b + alphaH d) + 2

theorem ground_run (hP : Does S P w H) (ha : InputBound g b a)
    (hz : Stage.Alphabet g (alphaH d) (residues d K)) :
    let r := (P.seq (direct n p m (logarithm d))).run (height g) (residues d K,a)
    S.Valid a r.val ∧ r.work ≤ w+directW m (logarithm d) ∧
      r.peak ≤ H (b+alphaH d)+2 := by
  have ha' : InputBound g (b+alphaH d) a :=
    ⟨ha.1.mono (by omega),ha.2.1.mono (by omega),ha.2.2.mono (by omega)⟩
  have hz' : Stage.Alphabet g (b+alphaH d) (residues d K) :=
    ⟨hz.1,hz.2.mono (by omega)⟩
  obtain ⟨y,x,he,hr⟩ := hP K g _ _ _ hz' ha'
  have hv := seq_meets he (direct_ok g y x (logarithm d))
  dsimp only
  rw [hv.1]
  exact ⟨identity_valid hr (logarithm_pos d),hv.2.1,hv.2.2.trans (by omega)⟩

theorem install_ok (hP : Does S P w H)
    (hb : ∀ i : Fin d, i.val.Prime → Branch S i.val (Q i) (smallW D d n p m w))
    (ha : InputBound g b a) :
    let r := (install P Q).run (height g) a
    S.Valid a r.val ∧ r.work ≤ installW D d n p m w ∧ r.peak ≤ installH H d b := by
  obtain ⟨hl,hz⟩ := alphabet_meets (A := Data n p m) a g d
  have h₀ : Meets ((Code.arg : Code (Data n p m) _).run (height g) a) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨q,hq,hq'⟩ := dispatched (P.seq (direct n p m (logarithm d))) Q g a
    (List.finRange d)
  have hr := seq_meets (pair_meets hl h₀) hq
  rw [List.length_finRange,add_zero,Nat.max_zero] at hr
  dsimp only [install]
  rw [hr.1]
  rcases hq' with ⟨he,hn⟩|⟨i,_,hp,he,hzero⟩
  · subst q
    have hu : Extension.Large K d := fun j => hn j (List.mem_finRange j)
    obtain ⟨hv,hw,hh⟩ := ground_run hP ha ⟨large_iff.mp hu,hz⟩
    have hc : w ≤ Extension.factor D d * w := Nat.le_mul_of_pos_left _ (by unfold Extension.factor; omega)
    exact ⟨hv,hr.2.1.trans (by unfold installW smallW; omega),
      hr.2.2.trans (by unfold installH; omega)⟩
  · subst q
    have hg : g = none := by
      cases g with
      | some f => exact (large_gauge f i hp hzero).elim
      | none => rfl
    subst g
    obtain ⟨hv,hw⟩ := valid_small (hb i hp) hp hzero a
    change Meets _ (exec (Q i) (residues d K,a)).val
      (alphaW d + (4*d+(exec (Q i) (residues d K,a)).work))
      (max (alphaH d) (exec (Q i) (residues d K,a)).peak) at hr
    rw [exec_zero] at hr
    exact ⟨hv,hr.2.1.trans (by unfold installW; omega),
      hr.2.2.trans (by unfold installH; omega)⟩

theorem synthesis {R : ℕ[X]} (hD : Available D) (hP : Does S P w H)
    (hR : ∀ a : Data n p m ℚ, installH H d (inputLength a) ≤ R.eval (inputLength a)) :
    ∃ q : Proc n p m (logarithm d), S.Works q (installW D d n p m w) R := by
  obtain ⟨Q,hQ⟩ := branches hD hP
  refine ⟨install P Q,fun K _ _ a => ?_,fun a => ?_⟩
  · have ha : InputBound none 0 a :=
      ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
    obtain ⟨hv,hw,_⟩ := install_ok hP hQ ha
    exact ⟨hv,hw⟩
  · obtain ⟨hv,hw,hh⟩ := install_ok hP hQ (input_small a)
    exact ⟨hv,hw,hh.trans (hR a)⟩

end Rank2.Primal

