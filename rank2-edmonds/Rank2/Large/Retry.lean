import Rank2.Large.WalkBack
import Rank2.Large.Upload

/-! Replay only the batch to which the current trace head belongs.
The work certificate includes recomputing the aligned pivots, all
three panels, and extracting the local sample. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Scheme Reporter

variable {d m a b h k s l n w H G c v f q : ℕ} {I J K O T B : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype T] [Online.Address T]
  [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {i : Fin m} {z : Fin d → K}
  {P Z : Matrix (Line m) (Line m) K} {L : Matrix O (Line m) K} {A : Matrix Unit (Line m) K}
  {u : LevelKernels d m a s T} {t : List (Fin m)}
  {D : Finset (Fin m)} {E : Finset (Line m)} {U : Finset J}
  {C : Batches m B k} {F : LevelKernels.Labels B m} {Y : B → Finset J}

abbrev Replay (α : Site m I J) (d : ℕ) (O : Type) := Both (α.Job d O) (LineRow m)

def recollectAt (k : Scheme n w H G) (α : Site m I J) (p : Zones (Fin m))
    (D : Finset (Fin m)) (i : D) (E : Finset (Line m)) (U : Finset J) (V : Finset (Line m)) :
    Code (α.Replay d O) (α.TestIn d (p.group i.val).card (U ⊕ E)) :=
  .pair (.pair (.seq .fst (.seq .snd (.seq .snd .fst))) .snd)
    (.pair (.seq .snd ((CompactIndex.compute (p.group i.val)).route fun t => getRows id t.outer))
      (.seq .fst ((build k α p V E U).seq ((localCode (p.group i.val) V).seq .snd))))

def recollect (k : Scheme n w H G) (α : Site m I J) (p : Zones (Fin m))
    (D : Finset (Fin m)) (i : D) (E : Finset (Line m)) (U : Finset J) :
    Code (α.Replay d O) (α.TestIn d (p.group i.val).card (U ⊕ E)) :=
  (upload p D).route (recollectAt k α p D i E U)

def rebuildCost (u : LevelKernels d m a s T) (w f : ℕ) :=
  matCost 1 u.n 4 + 50*w + readCost f u.n u.wide + 6*(u.n*u.n) + uploadCost m a

omit [Online.Address O] [Online.Address T] in
theorem recollect_ok (k : Scheme n w H G) (i : D)
    (hp : Prepared u p e x D E U P Z L g f h l v)
    (hb : Meets ((build k α p (covered p D) E U).run (height g) (x.job L z P))
      (x.input L z (covered p D) E U P) (50*w) h) (A : Matrix Unit (Line m) K) :
    Meets ((recollect k α p D i E U).run (height g) (x.job L z P,A))
      (startAt x A i.val p z (localTask x (p.group i.val) E U P))
      (rebuildCost u w f) (max h 2) := by
  obtain ⟨F,hF⟩ := hp.exact.chart
  have hl := localCode_ok x g L z hF hp.exact.split hp.test.valid
    (hp.test.valid.closed i.val) (covered_mem p i) hp.rows
    (line_bound hp.test.valid u.hi i.val) hp.size hp.batch
  have hj : Meets ((Code.fst : Code (α.Replay d O) _).run (height g) (x.job L z P,A))
      (x.job L z P) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ho : Meets ((Code.pair (.seq .fst (.seq .snd (.seq .snd .fst))) .snd :
      Code (α.Replay d O) _).run (height g) (x.job L z P,A)) (x.frame,A) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ha : Reads g (Code.snd : Code (α.Replay d O) _) (x.job L z P,A) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hc := CompactIndex.compute_ok (p.group i.val) (height g) (W := LineRow m) A
  have hfee := CompactIndex.fee_le (line_bound hp.test.valid u.hi i.val)
  have hr := seq_meets ha (hc.route (f := fun t => getRows id t.outer)
    (rectangular_take g A id (label (p.group i.val))))
  let X := localTask x (p.group i.val) E U P
  let Q := (z,localM (p.group i.val) x.center,X)
  have hx : Meets ((Code.snd : Code (Review.Task d (p.group i.val).card O (U ⊕ E)) _).run
      (height g) (L*(axis K (p.group i.val))ᵀ,Q)) Q 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  unfold startAt
  rw [mul_axis]
  have hu := upload_ok hp.test.valid D (height g) (W := α.Replay d O) (x.job L z P,A)
  refine (hu.route (f := recollectAt k α p D i E U) (pair_meets ho (pair_meets hr
    (seq_meets hj (seq_meets hb (seq_meets hl hx)))))).weaken ?_ (by omega)
  have hh := matCost_mono Fintype.card_unit.le (line_bound hp.test.valid u.hi i.val)
    (le_refl 4)
  unfold rebuildCost
  omega

def retry (q : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (C : Batches m B k) (p : Zones (Fin m)) (i : Fin m) (t : List (Fin m))
    (F : LevelKernels.Labels B m) (Y : B → Finset J) (O : Type) [Fintype O] [Online.Address O] :
    Flow (α.Replay d O) (LineRow m) (Answer m) :=
  let j := C.owner i
  let r : C.block j := ⟨i,C.contains i⟩
  ((arrange u α p (F j) O).left _).bind fun E =>
    (walkBack q u α p i t (Large.sources (Y j) E)).pre
      (recollect q α p (C.block j) r E (Y j))

def retryWork (u : LevelKernels d m a s T) (w f : ℕ) :=
  alignmentCost m u.w + rebuildCost u w f + stepWork u w

def retryPeak (u : LevelKernels d m a s T) (n H G b h c : ℕ) :=
  roof u.n u.H u.D h 9 + max (roof n H G h 21) 2 + stepPeak u n H G b h c

set_option maxHeartbeats 600000 in
omit [Online.Address T] in
theorem retry_ok (k' : Scheme n w H G) (hs : Reach.Structure) (hz : Stage.Alphabet g b z)
    (hf : Capacity u n w p e x Z L g f h l v)
    (hb : Available C n p x F Y P Z g v)
    (hi : Focus p L x.center e.rhs Z i t A) (ha : Row.Short g c A) (ht : t.length ≤ q) :
    ∃ B' o, Backed p L x.center e.rhs Z B' o ∧ Priced g (q+1) (c + rowStep u n H G b h) B' o ∧
      Flow.Holds (retry k' u α C p i t F Y O) (height g) (x.job L z P,A) B' o
        (retryWork u w f) (retryPeak u n H G b h c) := by
  let j := C.owner i
  let r : C.block j := ⟨i,C.contains i⟩
  obtain ⟨P',E,hP,hE,hc,h₁⟩ := arrange_ok hf (hb.back j) (hb.right j) (hb.room j) z
  obtain ⟨hp,h₂⟩ := build_ok k' hf (hb.room j) z hP hE hc
  have h₃ := recollect_ok k' r hp h₂ A
  have hr := hc.sources hf.survey.valid (hf.survey.valid.closed i) (covered_mem p r)
    hf.right hf.survey.prior
  obtain ⟨F',hF⟩ := hc.chart
  obtain ⟨hX,hY⟩ := hp.bounded.local_small hF hc.split hf.survey.valid
    (hf.survey.valid.closed i) (covered_mem p r) (hp.two.trans hp.small)
  obtain ⟨B',o,hb',hp',hw⟩ := walkBack_ok k' u hs hz hf.survey hi hr hf.snapshot ha
    hX hY hf.group hp.size ht
  have hv := Flow.Holds.bind (h₁.left (C := LineRow m) A)
    (f := fun E => (walkBack k' u α p i t (Large.sources (Y j) E)).pre
      (recollect k' α p (C.block j) r E (Y j))) (hw.pre h₃)
  exact ⟨B',o,hb',hp',hv.weaken (by unfold retryWork; omega)
      (by unfold retryPeak; omega)⟩

end Rank2.Large.Site
