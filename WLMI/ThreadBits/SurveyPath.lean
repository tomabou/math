import WLMI.ThreadBits.SurveyEasy

/-! # Allowance rules for inexpensive wrappers -/
noncomputable section
namespace WLMI.ThreadBits.Scanning
open Twin (tree)
variable {a b c : Twin.Tree} {n k l m : ℕ}

theorem Easy.after (ha : clean a) (hb : Easy b k) : Easy (.seq a b) k :=
  (Easy.seq (.free ha) hb).mono (by omega)

theorem Easy.before (ha : Easy a k) (hb : clean b) : Easy (.seq a b) k :=
  Easy.seq ha (.free hb)

theorem Easy.fst (ha : Easy a k) (hb : clean b) : Easy (.pair a b) k :=
  (Easy.pair ha (.free hb)).mono (by omega)

theorem Easy.snd (ha : clean a) (hb : Easy b k) : Easy (.pair a b) k :=
  (Easy.pair (.free ha) hb).mono (by omega)

theorem Easy.both (ha : Easy a k) (hb : Easy b k) : Easy (.pair a b) k :=
  (Easy.pair ha hb).mono (by omega)

theorem Easy.either (ha : clean a) (hb : Easy b k) (hc : Easy c k) : Easy (.sum a b c) k :=
  (Easy.sum (.free ha) hb hc).mono (by omega)

theorem Easy.cases (ha : clean a) (hb : Easy b k) (hc : Easy c k) : Easy (.option a b c) k :=
  (Easy.option (.free ha) hb hc).mono (by omega)

theorem Easy.ball (ha : Easy a 0) (hb : Easy b 0) : Easy (.fold n a b) 0 :=
  (Easy.fold ha hb).mono (by simp)

theorem clean.stream (ha : clean a) (hb : clean b) : clean (.stream n a b) := by
  rw [clean,ha,hb]; rfl

end WLMI.ThreadBits.Scanning
