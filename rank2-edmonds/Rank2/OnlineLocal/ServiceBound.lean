import Rank2.OnlineLocal.RunStation
import Rank2.OnlineLocal.FrameBound
import Rank2.OnlineFast.LabelBound

/-! The old square-service proof transfers to one fixed matrix
configuration and one fixed radix. No size-dependent search for
components is needed in the running algorithm. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.StationRun
open Online Local Local.Square UniformMM Forest UniformForest Polynomial
variable {m p d c b k : ℕ} {ε D : ℝ} {E : ℕ[X]}

def groups (hk : 2 ≤ k) (d n : ℕ) : Tagger d n :=
  ⟨Guard.wrap (OnlineFast.groups k d n),
    (OnlineFast.groupEC hk d n).relabel (by rw [Guard.spec_wrap])⟩

@[simp] theorem groups_eq (hk : 2 ≤ k) (d n : ℕ) :
    (groups hk d n).labels.spec = OnlineFast.groups k d n := Guard.spec_wrap _

theorem projection :
    ∃ P : ℕ[X], ∀ m p : ℕ, p ≤ 4*Rank2.width m → ∀ Y : Memory m p,
      Station.Projects Y (Station.project Y) (1000*Rank2.width m^2) P := by
  obtain ⟨P,hP⟩ := Station.projectPeak_bound
  refine ⟨P,?_⟩
  intro m p hp Y K _ _ g h C R x v hC hR hv hf
  have he := (Station.project_ok hC hR hv hf x).weaken
    (Station.projectWork_bound m p hp) (hP m p h)
  exact ⟨he.run,he.low⟩

noncomputable def family (B : Config) (k : ℕ) (w : Worker d m p) : Routine d m p :=
  routine (frame B m p) (OnlineFast.groups k d (2*m)) w

def Supports (B : Config) (k : ℕ) (D ε : ℝ) (E : ℕ[X]) : Prop :=
  ∃ (U : ℝ) (P : ℕ[X]), 0 < U ∧
    ∀ d m p : ℕ, 2*k ≤ d → p ≤ 4*Rank2.width m →
      ∀ w : Worker d m p, Rated w D ε E → Certified (family B k w) U ε P

theorem supports (hk : OnlineFast.Radix k ε) (hD : 0 < D) (E : ℕ[X]) :
    ∃ B, Supports B k D ε E := by
  have hε := hk.pos
  obtain ⟨B,G,_,hB⟩ := UniformMM.square hε
  obtain ⟨U,hu,hf⟩ := frames (by linarith : 2 < 9/4+ε) hB
  obtain ⟨V,PH,hv,hl⟩ := OnlineFast.labels hk
  obtain ⟨PL,hj⟩ := projection
  obtain ⟨P,hP⟩ := Square.height_bound E PL PH G
  let W := 46*U + (1000:ℝ) + 1000 + 4*V*(2:ℝ)^(1+ε)
  have hW : 0 < W := by unfold W;positivity
  refine ⟨B,D+W,P,by positivity,?_⟩
  intro d m p hd hp w hw
  obtain ⟨u,ha,hu'⟩ := hf m p hp
  obtain ⟨t,hb,ht⟩ := hl d (2*m) hd
  refine ⟨by positivity,?_⟩
  intro A C Y l
  exact ha.session hb (hj m p hp) (hw _ _ Y _) hD hW
    (Square.total_bill (c:=1000) hε hv hu' ht) (fun h => hP _ _ _ h hp)

@[macro_inline] def engine {w : Worker d m p} (B : Config) (hk : 2 ≤ k) (hw : Works w c b) :
    ∀ u : Archive m p, FF' (Square.run (family B k w) u.model) squareResult
      (fee m c) (extra m b) :=
  fun u => (play B (groups hk d (2*m)) hw u).relabel (by rw [groups_eq];rfl)

@[macro_inline] def obtainRunner {w : Worker d m p} (B : Config) (hk : 2 ≤ k)
    (hw : Works w c b) : Runner d m p (fee m c) (extra m b) :=
  ⟨Guard.wrap (family B k w),fun u =>
    (engine B hk hw u).relabel (by rw [Guard.spec_wrap])⟩

end Rank2.OnlineLocal.StationRun
