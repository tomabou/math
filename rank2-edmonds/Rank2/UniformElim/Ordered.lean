import Rank2.UniformElim.BuildPriority
import Rank2.UniformElim.Verified

/-! Rank, selected inverse and masks for the two ordered bases in one
execution. No additional operations are needed for the stronger guarantee. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM Run

variable {h w n C b t N H : ℕ} {B : Config} {D s : ℝ}
  {K : Type} [Field K] [DecidableEq K]

theorem labeled_priority (hp : UniformMM.Solves B C 1 1 1 s) (hn : 0 < n)
    (hi : h ≤ n) (hj : w ≤ n) (M : Matrix (Fin h) (Fin w) K) (f : K → ℕ) :
    Priority M (((labeled B n h w).code.run f M).val.1.2) := by
  have he : ((labeled B n h w).code.run f M).val.1 =
      ((build B n h w).code.run f M).val := by
    simp only [labeled, Emission.code_seq, Emission.code_pair, Emission.code_arg,
      Code.run, Run.bind, Run.pure]
  rw [he]
  exact build_priority hp hn hi hj M f

def Ordered (p : Emit (Grid h w) (Report h w)) (t N H : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (M : Matrix (Fin h) (Fin w) K), Small g b M →
    ∃ (r : ℕ) (P : Matrix (Fin w) (Fin h) K) (u : Fin h → Bool) (v : Fin w → Bool),
      Meets (p.code.run (height g) M) ((r,P),u,v) t (Elim.limit N b H) ∧
      Selected M r P u v ∧ Priority M P

theorem Solves.ordered (hp : Solves B C D s) (hm : UniformMM.Solves B C 1 1 1 s)
    (hs : 2 ≤ s) (hn : 0 < n) (hi : h ≤ n) (hj : w ≤ n) :
    let p := Rank2.UniformElim.labeled B n h w
    ∃ t, Ordered p t (4*n) (C*(4*n)) ∧ ((p.work+t:ℕ):ℝ) ≤ (D+66)*(n:ℝ)^s := by
  obtain ⟨t,ht,hc⟩ := hp.labeled hs hn hi hj
  refine ⟨t,?_,hc⟩
  intro K _ _ g b M hx
  obtain ⟨r,P,u,v,hr,hsel⟩ := ht K g b M hx
  have he := labeled_priority hm hn hi hj M (height g)
  rw [hr.1] at he
  exact ⟨r,P,u,v,hr,hsel,he⟩

theorem report_priority (hp : UniformMM.Solves B C 1 1 1 s) (hn : 0 < n)
    (hi : h ≤ n) (hj : w ≤ n) (M : Array2 K h w) (f : K → ℕ) :
    Priority (graph M) (graph (report B n f M).val.1.2) := by
  let p := labeled B n h w
  let r := report B n f M
  have he : ((r.val.1.1, graph r.val.1.2), r.val.2.1.get, r.val.2.2.get) =
      (p.code.run f (graph M)).val := (Tape.agrees f p.tape M).1
  have h₀ := labeled_priority hp hn hi hj (graph M) f
  rw [← he] at h₀
  exact h₀

theorem Solves.ordered_report (hp : Solves B C D s) (hmm : UniformMM.Solves B C 1 1 1 s)
    (hs : 2 ≤ s) (hn : 0 < n) (hi : h ≤ n) (hj : w ≤ n) {g : Gauge K}
    {M : Array2 K h w} (hm : Small g b (graph M)) :
    let z := Rank2.UniformElim.report B n (height g) M
    Selected (graph M) z.val.1.1 (graph z.val.1.2) z.val.2.1.get z.val.2.2.get ∧
      Priority (graph M) (graph z.val.1.2) ∧ (graph M).rank = z.val.1.1 ∧
      (z.work:ℝ) ≤ (D+66)*(n:ℝ)^s ∧ z.peak ≤ Elim.limit (4*n) b (C*(4*n)) := by
  obtain ⟨hsel,h₀⟩ := hp.report hs hn hi hj hm
  exact ⟨hsel,report_priority hmm hn hi hj M (height g),h₀⟩

theorem ordered_of_square (hs : 2 < s) (hp : UniformMM.Solves B C 1 1 1 s) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ), 0 < n → ∀ (h w : ℕ), h ≤ n → w ≤ n →
      let p := labeled B n h w
      ∃ t, Ordered p t (4*n) (C*(4*n)) ∧ ((p.work+t:ℕ):ℝ) ≤ D*(n:ℝ)^s := by
  obtain ⟨D,hD,h⟩ := of_square hs hp
  exact ⟨D+66,by positivity,fun _ hn _ _ hi hj => h.ordered hp hs.le hn hi hj⟩

end Rank2.UniformElim
