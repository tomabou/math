import Rank2.UniformPre.Finish
import Rank2.UniformPre.Height

/-! Uniform compression of a width-two pencil, with a fixed rational
slack parameter. The same matrix operations are used for all fields. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}
open Polynomial

theorem Solves.plain (hs : Solves B C D s) [DecidableEq K] (a : Data n p m K) :
    let r := run B (fun _ => 0) a
    Shifted a r.val ∧ (r.work:ℝ) ≤ D*(extent n p m:ℝ)^s :=
  let ht := hs n p m K none 0 a ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
  ⟨ht.1,ht.2.1⟩

theorem Solves.coverage (hs : Solves B C D s) :
    ∃ P : ℕ[X], ∀ n p m : ℕ, ∀ a : Data n p m ℚ,
      let r := run B bits a
      let b := P.eval (inputLength a)
      Shifted a r.val ∧ (r.work:ℝ) ≤ D*(extent n p m:ℝ)^s ∧ r.peak ≤ b ∧
        Pencil.InputBound Rank2.rational b r.val.2 ∧
        (0<n → 0<p → inputLength r.val.2 ≤ b) := by
  obtain ⟨P,hP⟩ := peak_polynomial C
  obtain ⟨Q,hQ⟩ := newLength_polynomial C
  refine ⟨P+Q,fun n p m a => ?_⟩
  obtain ⟨h₀,hw,hb,hx⟩ := hs n p m ℚ Rank2.rational _ a (input_small a)
  have hl := (hP n p m a).trans (Nat.le_add_right _ (Q.eval (inputLength a)))
  simp only [eval_add]
  exact ⟨h₀,hw,hb.trans hl,⟨hx.1.mono hl,hx.2.1.mono hl,hx.2.2.mono hl⟩,
    fun hn hp => (length_le hx).trans ((hQ n p m hn hp a).trans (Nat.le_add_left ..))⟩

end Rank2.UniformPre
