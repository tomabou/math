import Rank2.UniformExtension.Schedule
import Rank2.Forest.FromPrime
import Rank2.Prime.Speed

/-! Assembly with metered preprocessing, metered extension construction
and one supplied search-program pair per width and recovery mode. Neither
the rectangular dimensions nor the field enter the choice of the pair.
This statement charges for generating the extension alphabet and its
scalar kernels, and does not charge for generating the search pair. -/
set_option autoImplicit false
namespace Rank2.Dynamic
open Matrix Run Pencil Compress Assembly Extension Recovery Polynomial
open UniformExtension (Coupled Side display allowance)
open UniformDense (pass tick)
variable {K : Type} [Field K] {n p m d w v t b C G D c : ℕ}
    {a : Data n p m K} {B : Basic m K} {g : Gauge K}
    {P Q H : ℕ[X]} {q u : Pass d m} {f : Inspect m}
    {w' : ℕ} {full : Bool} {r : Side d m (UniformExtension.width d)}
    {cfg : UniformMM.Config} {s U : ℝ}
attribute [local irreducible] Pencil.rank


def Target (ε : ℝ) : Prop :=
  ∃ (cfg : UniformMM.Config) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (m : ℕ) (full : Bool),
    ∃ (T : Device m), ∀ n p : ℕ, ∃ w : ℕ,
      Works full cfg T n p w P ∧ (w:ℝ) ≤
        D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(exponent full ε))

theorem search {δ : ℝ} (hδ : 0 < δ) (hs : Stage.Main δ) (hr : Stage.Warm δ) :
    Target (δ+δ) := by
  obtain ⟨a,A,P,hA,hq⟩ := hs
  obtain ⟨r,T,Q,hT,hu⟩ := hr
  obtain ⟨H,hh⟩ := envelope Q
  obtain ⟨cfg,C,hC,hp⟩ := UniformMM.square (add_pos hδ hδ)
  let s : ℝ := 9/4+(δ+δ)
  have hs : 2 < s := by unfold s;linarith
  obtain ⟨U,hU,hel⟩ := UniformElim.of_square hs hp
  obtain ⟨G,V,hV,hf⟩ := inspection hδ
  obtain ⟨D,hd⟩ := UniformExtension.compatible
  let c := 1+a+r
  obtain ⟨L,hL,hl⟩ := polylog (show 0 < c by unfold c; omega) hδ
  obtain ⟨R,hR⟩ := crest_poly P Q H C G c
  let E := factorC D c L A T V
  have hE : 0 ≤ E := by unfold E factorC answerC; positivity
  let F := (7*(C:ℝ)+3*U+5000)*2^s
  have hF : 0 < F := by unfold F; positivity
  refine ⟨cfg,F+E+500,R,by positivity,fun m full => ?_⟩
  obtain ⟨q,w,hq',hw⟩ := hq _ _ _ _ (size (show a ≤ c by unfold c;omega) m)
  obtain ⟨u,w',hu',hw'⟩ := hu _ _ _ _ (size (show r ≤ c by unfold c;omega) m)
  obtain ⟨f,v,hf',hv⟩ := hf m
  obtain ⟨z,hz⟩ := hd _ _ (answer full q u f)
  refine ⟨⟨_,answer full q u f,z⟩,fun n p => ?_⟩
  have hc : UniformPre.Ready cfg C U s (UniformPre.span n p m) :=
    ⟨by unfold UniformPre.span;omega,hp,hel⟩
  have ht := UniformPre.scaled hs.le hU C n p m
  have h₁ := charge_bound hδ hA hT hV hL (hl m) hw hw' hv full D
  exact ⟨_,certified hc hq' hu' hh hf' hz (hR n p m),
    budget_bound hF hE (by unfold exponent; split <;> linarith) ht h₁⟩

theorem edmonds {ε : ℝ} (he : 0 < ε) : Target ε := by
  have h := prime_transfers (fun _ hp => Prime.speed_all hp)
  have warm : ∀ δ : ℝ, 0 < δ → Stage.Warm δ := fun _ hδ => Meso.warm hδ (h.small _ hδ)
  have step : ∀ η : ℝ, 0 < η → Local.Improve.Speed η :=
    fun _ hδ => Local.Improve.speed hδ h.stationary (warm _ (by norm_num))
  have hl := pivotLocal (half_pos he) step
  have hm := Meso.middle (half_pos he) (h.small _ (half_pos he))
    (h.medium _ (half_pos (half_pos he)))
  have hb := first_stage (warm _ (by norm_num)) (half_pos he).le
  have ht := search (half_pos he) (Stage.main hb hl hm) (warm _ (half_pos he))
  rwa [show ε/2+ε/2=ε by ring] at ht

end Rank2.Dynamic
