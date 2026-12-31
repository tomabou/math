import Rank2.Internal.BagInfo
import Rank2.Internal.FourScan

/-! Materialize the two-way boundary checks once. The later searches
operate exclusively on these flags and ordinary adjacency flags. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Frag
open Rank2.Prime (Edge)

abbrev Flags (m : ℕ) := Both (Network m) (Both (Info m) (Edges m))
abbrev Readout (d m : ℕ) := Both (Booklet d m) (Flags m)
abbrev Survey (d m : ℕ) := Both (Both (Booklet d m) (Network m)) (Info m)

variable {K : Type} [Field K] [DecidableEq K] {m n d h : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {f p : Fin m → Fin m}
    {σ : Fin n → Fin m} {r : Directory m} {W : Cells m K}

def flags (W : Cells m K) (f p : Fin m → Fin m) : Flags m K :=
  ((Bag.matrix (Edge W),f),(active (Edge W) f,p),Bag.matrix (Check W f p))

def sample (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
    (r : Directory m) (f p : Fin m → Fin m) : Survey d m K :=
  ((booklet z a C b r f,Bag.matrix (Edge (Rect.normal a C b)),f),
    active (Edge (Rect.normal a C b)) f,p)

def output (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
    (r : Directory m) (f p : Fin m → Fin m) : Readout d m K :=
  (booklet z a C b r f,flags (Rect.normal a C b) f p)

omit [DecidableEq K] in
theorem low_flags (g : Gauge K) (W : Cells m K) (f p : Fin m → Fin m) :
    Low g 0 (Flags m) (flags W f p) :=
  ⟨⟨fun _ _ => trivial,low_track g f⟩,⟨fun _ => trivial,low_track g p⟩,fun _ _ => trivial⟩

def graphF (d m : ℕ) : Code (Booklet d m) (Network m) :=
  .pair (.seq (.seq (.seq .fst .fst) .fst) (Docket.graph d m)) .snd

theorem graphF_ok (hi : Setup g h z a C b) (r : Directory m) (f : Fin m → Fin m) :
    Cost g (graphF d m) (booklet z a C b r f)
      (Bag.matrix (Edge (Rect.normal a C b)),f) (Docket.graphW m) h := by
  have hl := Peek.fst (A := Desk d m) (B := Track m) g (desk z a C b r) f
  have hr := Cost.snd (A := Desk d m) (desk z a C b r) (low_track g f)
  exact (((Docket.graph_ok hi.low.1).pull hl.left.left).pair hr).weaken le_rfl (by simp)

def onSurvey (d m : ℕ) : Code (Survey d m) (Docket d m) :=
  .seq (.seq (.seq .fst .fst) .fst) .fst

def measureSlots (d : ℕ) (u t : Fin m) : Fin 4 → SiteAddr (Survey d m) m :=
  let x : Code (Survey d m) (AddrV m) := .atIdx (.seq (.seq .fst .snd) .snd) t
  ![.read (.seq .snd .snd) x,x,.addr u,.addr t]

def measure (d : ℕ) (u t : Fin m) : Code (Survey d m) Flag :=
  .seq (Read.data (Docket.table (onSurvey d m)) (Docket.rows (onSurvey d m))
    (measureSlots d u t)) Gate.probe

def collect (d m : ℕ) : Code (Survey d m) (Flags m) :=
  .pair (.seq .fst .snd) (.pair .snd (.tab fun u => .tab (measure d u)))

def measuredH (h : ℕ) := max h (cap Gate.probe*(h+1))
def collectW (m : ℕ) := m*(m*(Gate.crossW+2)+2)

theorem measure_ok (hi : Setup g h z a C b) (r : Directory m) (f p : Fin m → Fin m)
    (u t : Fin m) :
    Tests g (measure d u t) (sample z a C b r f p) (Check (Rect.normal a C b) f p u t)
      Gate.crossW (measuredH h) := by
  let W := Rect.normal a C b
  have hl := Peek.fst (A := Both (Booklet d m) (Network m)) (B := Info m)
    g (booklet z a C b r f,Bag.matrix (Edge W),f) (active (Edge W) f,p)
  have hr := Peek.snd (A := Both (Booklet d m) (Network m)) (B := Info m)
    g (booklet z a C b r f,Bag.matrix (Edge W),f) (active (Edge W) f,p)
  have ht := (hl.right.right.cost (low_track g f)).get t
  have hu := (hr.right.cost (low_track g p)).read ht
  have hv : Docket.Valid g h (onSurvey d m) (sample z a C b r f p) z a C b :=
    ⟨hl.left.left.left,hi.low,hi.inj⟩
  have hs : Addresses g (measureSlots d u t) (sample z a C b r f p) ![p (f t),f t,u,t] := by
    intro i
    fin_cases i
    · exact hu.weaken (by decide) le_rfl
    · exact ht.weaken (by decide) le_rfl
    · exact (Cost.addr g (sample z a C b r f p) u).weaken (by decide) le_rfl
    · exact (Cost.addr g (sample z a C b r f p) t).weaken (by decide) le_rfl
  exact ⟨_,(hv.data_ok hs).fixed Gate.probe,Gate.ev_probe ![p (f t),f t,u,t]⟩

theorem collect_ok (hi : Setup g h z a C b) (r : Directory m) (f p : Fin m → Fin m) :
    Cost g (collect d m) (sample z a C b r f p) (flags (Rect.normal a C b) f p)
      (collectW m) (measuredH h) := by
  let W := Rect.normal a C b
  have hl := Peek.fst (A := Both (Booklet d m) (Network m)) (B := Info m)
    g (booklet z a C b r f,Bag.matrix (Edge W),f) (active (Edge W) f,p)
  have hr := Peek.snd (A := Both (Booklet d m) (Network m)) (B := Info m)
    g (booklet z a C b r f,Bag.matrix (Edge W),f) (active (Edge W) f,p)
  have hu := Cost.table (I := Fin m) (B := Mask m) (v := Bag.matrix (Check W f p))
    (fun i => tab_mask (S := {j | Check W f p i j}) (measure_ok hi r f p i))
  rw [Fintype.card_fin] at hu
  have h₀ := low_flags g W f p
  exact ((hl.right.cost (h := 0) h₀.1).pair
    ((hr.cost (h := 0) h₀.2.1).pair hu)).weaken (by unfold collectW; omega) (by omega)

def survey (d m : ℕ) : Code (Booklet d m) (Flags m) :=
  .keep (graphF d m) (.keep (.seq .snd (prepare m)) (collect d m))

def surveyW (m : ℕ) := Docket.graphW m + (infoW m + collectW m)
def surveyH (h : ℕ) := max h (max 12 (measuredH h))

theorem survey_ok (hi : Setup g h z a C b) (r : Directory m) (hf : Frame (Rect.normal a C b) f σ) :
    ∃ p, Pivots (Rect.normal a C b) f p ∧
      Cost g (survey d m) (booklet z a C b r f) (flags (Rect.normal a C b) f p)
        (surveyW m) (surveyH h) := by
  obtain ⟨p,hp,hc⟩ := prepare_ok g hf
  have ht := hc.pull (Peek.snd (A := Booklet d m) g (booklet z a C b r f) _)
  exact ⟨p,hp,(graphF_ok hi r f).keep (ht.keep (collect_ok hi r f p))⟩

end Rank2.Internal.Sack
