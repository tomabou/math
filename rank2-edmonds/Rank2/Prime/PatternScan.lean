import Rank2.Prime.LineScan

/-! Testing the homogeneous Naji pattern, straightness, and the full weighted wedge equations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open BoolMM Star.Scout

def single (W : Cells m K) (i j : Fin m) :=
  Far W i j ∧ gap W i j ≠ 0 ∧ gap W j i = 0
def anomaly (W : Cells m K) : Test m := fun i k j =>
  Edge W i k ∧ Edge W j k ∧ single W i j

def singleF (i j : Fin m) : Code (WeightInput d m) Flag :=
  both (farF i j) (both (opposite (.isZero (getGap .snd (.addr i) (.addr j))))
    (.isZero (getGap .snd (.addr j) (.addr i))))

def probeAngles (E : Supply d m) : WeightCode d m :=
  Star.Scout.seek E.o E.lib edgeF (fun k j => edgeF j k) singleF

theorem probeAngles_ok (ha : Available E T need) (h₀ : Ready g h z W) :
    Executes T g h 1 (probeAngles E) (z,W) (Found (anomaly W)) := by
  apply ha.seek (X := Edge W) (Y := fun k j => Edge W j k) (Z := single W)
    (edge_test h₀) (fun k j => edge_test h₀ j k) _ (fun _ _ _ => Iff.rfl)
  intro i j
  apply Atomic.test h₀.input
  · simp only [singleF,farF,far,ne,both,opposite,Bridge.Scene.same,getGap,getR,getP,getH,box,
      Code.get,Code.atIdx,Code.sub,cap]
    decide
  rw [singleF,val_both,farF,far_iff,val_both,val_opposite,val_isZero,val_isZero,
    decide_eq_true_eq,decide_eq_true_eq]
  rfl

omit [DecidableEq K] in
theorem pattern_of (hw : Standard W) (hl : Lines W)
    (hn : ∀ i k j, ¬anomaly W i k j) : Pattern W := by
  constructor
  · intro i j e
    rw [bit_zero,hw.defect_eq,hw.nogap e]
  · intro i j k e hi hj
    rw [bits_iff,hw.defect_eq,hw.defect_eq,
      hl (i := i) (j := j) (k := k) ⟨fun eq => e (eq ▸ hj),hi⟩ ⟨fun eq => hw.back e (eq ▸ hi),hj⟩ e]
  intro i j k h hh e f
  rw [bits_iff,hw.defect_eq,hw.defect_eq]
  have he : Far W i j := ⟨h,hh⟩
  constructor
  · intro a; by_contra b
    exact hn j k i ⟨f,e,hw.sym he,b,a⟩
  intro b; by_contra a
  exact hn i k j ⟨e,f,he,a,b⟩

def shape (E : Supply d m) : Task d m :=
  chain (lineCheck E false)
    (dispatch E.o (probeAngles E) (fun i k j => triple i j k) (pass E.o))

theorem shape_ok (ha : Available E T need) (h₀ : Ready g h z W) (hw : Standard W) :
    Executes T g h 13 (shape E) (z,W) (Check W 3 (Pattern W ∧ Lines W)) := by
  apply then_check (L := 6) (line_ok ha h₀ hw false (by simp))
  intro hl
  apply dispatch_ok (n := 1) E.o h₀.input (probeAngles_ok ha h₀)
  · rintro i k j ⟨e,f,hn,hij,hji⟩
    apply three i j k le_rfl
    intro _ hm hi hj hk
    exact hij ((angle_iff e f ((hm.silent hw).angle_zero hi hj hk hn.2 e f)).mpr hji)
  intro hn
  exact accept _ ⟨pattern_of hw hl hn,hl⟩

def straight (E : Supply d m) : Task d m := chain (lineCheck E false) (lineCheck E true)

theorem straight_ok (ha : Available E T need) (h₀ : Ready g h z W) (hw : Standard W)
    (ht : Full W ∨ Half W) :
    Executes T g h 13 (straight E) (z,W) (Check W 3 (Straight W)) := by
  apply then_check (L := 6) (line_ok ha h₀ hw false (by simp))
  intro hl
  exact (line_ok ha h₀ hw true (fun _ => ht)).imp (fun _ h => h.imp (fun hc => ⟨hl,hc⟩))

def enrich (E : Supply d m) : Task d m :=
  chain (straight E) (dispatch E.o (E.weight .full) (fun i j k => triple i j k) (pass E.o))

theorem enrich_ok (ha : Available E T true) (h₀ : Ready g h z W) (hw : Standard W)
    (hg : Naji.Prime (Edge W)) (hf : Full W) :
    Executes T g h 20 (enrich E) (z,W) (Check W 3 (Numeric.Rich W)) := by
  apply then_check (L := 6) (straight_ok ha h₀ hw (.inl hf))
  intro hs
  apply dispatch_ok (n := 1) E.o h₀.input (ha.weighted h₀ hw hs (r := .full) hf)
  · rintro i j k ⟨hn,e,f,hv⟩
    apply three i j k le_rfl
    intro _ hm hi hj hk
    exact hv ((hm.silent hw).angle_zero hi hj hk hn.2 e f)
  intro hn
  refine accept _ ⟨hw,hf,hg,hs,?_⟩
  intro i j k h e f
  by_contra a
  exact hn i j k ⟨h,e,f,a⟩

end Scan

end Rank2.Prime
