import Rank2.Forest.GridDispatch

/-! Close the working alphabet, retaining the input scalar α. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Extension Pencil Code Run Polynomial

variable {full : Bool} {n p m d w D b : ℕ} {K : Type} [Field K] [DecidableEq K]
    {P : Worker d n p m} {H : ℕ → ℕ} {a : Data n p m K} {g : Gauge K} {α : K}
    {Q : Fin d → Worker d n p m}

def install (P : Worker d n p m) (Q : Fin d → Worker d n p m) : Program n p m :=
  (.pair (alphabet d) Code.arg : Code (Query n p m) _).seq
    (chooseBranch P Q (List.finRange d))

theorem ground_run (hP : Does full P w H) (ha : InputBound g b a)
    (hz : Stage.Alphabet g (alphaH d) (residues d K)) (hα : Third α) (hc : height g α ≤ b) :
    let r := P.run (height g) (residues d K,a,α)
    Valid full a α r.val ∧ r.work ≤ w ∧ r.peak ≤ H (b+alphaH d) := by
  have ha' : InputBound g (b+alphaH d) a :=
    ⟨ha.1.mono (by omega),ha.2.1.mono (by omega),ha.2.2.mono (by omega)⟩
  have hz' : Stage.Alphabet g (b+alphaH d) (residues d K) :=
    ⟨hz.1,hz.2.mono (by omega)⟩
  obtain ⟨y,he,hr⟩ := hP K g _ _ _ α hz' ha' hα (by omega)
  dsimp only
  rw [he.1]
  exact ⟨hr,he.2⟩

theorem install_ok (hP : Does full P w H)
    (hb : ∀ i : Fin d, i.val.Prime → Branch full i.val (Q i) (smallW D d n p m w))
    (ha : InputBound g b a) (hα : Third α) (hc : height g α ≤ b) :
    let r := (install P Q).run (height g) (a,α)
    Valid full a α r.val ∧ r.work ≤ Primal.installW D d n p m w ∧
      r.peak ≤ Primal.installH H d b := by
  obtain ⟨hl,hz⟩ := alphabet_meets (A := Query n p m) (a,α) g d
  have h₀ : Meets ((Code.arg : Code (Query n p m) _).run (height g) (a,α)) (a,α) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨q,hq,hq'⟩ := dispatched P Q g (a,α) (List.finRange d)
  have hr := seq_meets (pair_meets hl h₀) hq
  rw [List.length_finRange,add_zero,Nat.max_zero] at hr
  dsimp only [install]
  rw [hr.1]
  rcases hq' with ⟨he,hn⟩|⟨i,_,hp,he,hzero⟩
  · subst q
    have hu : Extension.Large K d := fun j => hn j (List.mem_finRange j)
    obtain ⟨hv,hw,hh⟩ := ground_run hP ha ⟨large_iff.mp hu,hz⟩ hα hc
    have hw' : w ≤ Extension.factor D d * w :=
      Nat.le_mul_of_pos_left _ (by unfold Extension.factor; omega)
    exact ⟨hv,hr.2.1.trans (by unfold Primal.installW Primal.smallW; omega),
      hr.2.2.trans (by unfold Primal.installH; omega)⟩
  · subst q
    have hg : g = none := by
      cases g with
      | some f => exact (large_gauge f i hp hzero).elim
      | none => rfl
    subst g
    obtain ⟨hv,hw⟩ := valid_small (hb i hp) hp hzero a hα
    change Meets _ (exec (Q i) (residues d K,a,α)).val
      (alphaW d + (4*d+(exec (Q i) (residues d K,a,α)).work))
      (max (alphaH d) (exec (Q i) (residues d K,a,α)).peak) at hr
    rw [exec_zero] at hr
    exact ⟨hv,hr.2.1.trans (by unfold smallW at hw; unfold Primal.installW; omega),
      hr.2.2.trans (by unfold Primal.installH; omega)⟩

theorem synthesis {R : ℕ[X]} (hD : Available D) (hP : Does full P w H)
    (hR : ∀ (a : Data n p m ℚ) (b : ℕ), inputLength a ≤ b → Primal.installH H d b ≤ R.eval b) :
    ∃ q : Program n p m, Works full q (Primal.installW D d n p m w) R := by
  obtain ⟨Q,hQ⟩ := branches hD hP
  refine ⟨install P Q,fun K _ _ a α hα => ?_,fun a α hα => ?_⟩
  · have ha : InputBound none 0 a :=
      ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
    obtain ⟨hv,hw,_⟩ := install_ok hP hQ ha hα le_rfl
    exact ⟨hv,hw⟩
  · have ha := input_small a
    have ht : InputBound rational (inputLength a + bits α) a :=
      ⟨ha.1.mono (by omega),ha.2.1.mono (by omega),ha.2.2.mono (by omega)⟩
    obtain ⟨hv,hw,hh⟩ := install_ok hP hQ ht hα (Nat.le_add_left ..)
    exact ⟨hv,hw,hh.trans (hR a _ (Nat.le_add_right ..))⟩

end Rank2.Triple
