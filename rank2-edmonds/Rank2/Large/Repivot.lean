import Rank2.Large.Order
import Rank2.Large.PatchOps

/-! Recover a local chart with pivots subordinate to a second
dictionary. Each group is visited through a label. Repeated visits
only change the projection, not its kernel. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Run Code Finset Submodule
variable {m a b c n w H D : ℕ} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {p : Zones (Fin m)} {G : Finset (Fin m)}
  {V : Submodule K (Line m → K)} {P : Matrix (Line m) (Line m) K}
  {J S : Finset (Line m)}

theorem line_card (m : ℕ) : Fintype.card (Line m) = m*2 := by
  simp [Line]

theorem line_bound (hp : p.Valid a) (ha : a*2 ≤ n) (i : Fin m) :
    Fintype.card (Line (p.group i).card) ≤ n := by
  rw [line_card]
  exact (Nat.mul_le_mul_right _ (hp.size i)).trans ha

namespace Scheme

def changePanel (e : Scheme n w H D) (t : CompactIndex.Book G)
    (F : Finset (Line G.card)) : Code (Mat (Line m) (Line m)) (Mat (Line m) (Line m)) :=
  .seq (.pair .arg (.seq (getRows t.outer t.outer)
    (e.calibrate F .arg).finish)) (Rewrite.panel t.outer)

abbrev Serve (m : ℕ) := Both (Mat (Line m) (Line m)) (PutMask.Map (Line m))

def repivot (e : Scheme n w H D) (G : Finset (Fin m)) :
    Code (Serve m) (Mat (Line m) (Line m)) :=
  (CompactIndex.compute G).route fun t =>
    ((CompactIndex.select t).runOn .snd).route fun F => .seq .fst (e.changePanel t F)

theorem repivot_ok (e : Scheme n w H D)
    (hp : Chart P J V) (hv : Divided p V) (hg : Closed p G) (hs : Seen S V)
    (hx : Small g b P) (hk : Fintype.card (Line G.card) ≤ n) :
    ∃ P' J', J' \ S ⊆ (J \ S) \ coords G ∧ Chart P' J' V ∧
      Reads g (e.repivot G) (P,PutMask.bits S) P' (16*w) (roof n H D b 9) := by
  have ht := CompactIndex.panel_ok G P g
  have hu : Small g b (localM G P) := by rw [localM_eq]; exact hx.submatrix _ _
  have h₀ : e.Done g b (localM G P) Code.arg (localM G P) 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hu
  obtain ⟨Q,F,hF,hQ,_,hr⟩ := calibrate_ok h₀ hk (hp.portion hv hg) (hs.portion hv hg)
  have hh : Reads g Code.arg P P 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hc := seq_meets (pair_meets hh (seq_meets ht hr.finish)) (hp.patch_ok hv hg g Q)
  have ha : Reads g (Code.fst : Code (Serve m) _) (P,PutMask.bits S) P 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hs' : Meets ((Code.snd : Code (Serve m) _).run (height g) (P,PutMask.bits S))
      (PutMask.bits S) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₁ := (CompactIndex.select_ok G S (height g)).runOn hs'
  have h₂ := CompactIndex.compute_ok G (height g) (W := Serve m) (P,PutMask.bits S)
  have h₃ := h₁.route (f := fun F => .seq .fst (e.changePanel (CompactIndex.canonical G) F))
    (seq_meets ha hc)
  have h₄ := h₂.route (f := fun t =>
    ((CompactIndex.select t).runOn .snd).route fun F => .seq .fst (e.changePanel t F)) h₃
  refine ⟨_,_,?_,hp.recalibrate hv hg hQ,h₄.weaken ?_ (by omega)⟩
  · intro i hi
    obtain ⟨hi,hs'⟩ := mem_sdiff.mp hi
    rcases mem_union.mp hi with hj|hj
    · obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj,hs'⟩,hj'⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact (hs' ((in_inside ..).mp (hF hu))).elim
  · have hh := CompactIndex.charges e (G := G) hk
    unfold CompactIndex.countLines at hh ⊢
    omega

def service (e : Scheme n w H D) (p : Zones (Fin m)) :
    List (Fin m) → Code (Serve m) (Mat (Line m) (Line m))
  | [] => .fst
  | i::l => .seq (.pair (e.repivot (p.group i)) .snd) (service e p l)

theorem service_ok (e : Scheme n w H D) (hp : Chart P J V) (hv : Divided p V)
    (h : p.Valid a) (hs : Seen S V) (ha : a*2 ≤ n)
    (hx : Generated g c V) (hb : chartBound (m*2) c ≤ b) (l : List (Fin m)) :
    ∃ P' J', J' \ S ⊆ (J \ S) \ coords l.toFinset ∧ Chart P' J' V ∧
      Reads g (e.service p l) (P,PutMask.bits S) P' (l.length*(16*w)) (roof n H D b 9) := by
  induction l generalizing P J with
  | nil =>
    refine ⟨P,J,?_,hp,⟨rfl,by simp [service,Code.run,Run.pure],Nat.zero_le _⟩⟩
    simp [coords]
  | cons i l ih =>
    obtain ⟨P₁,J₁,hJ₁,h₁,hr₁⟩ := e.repivot_ok hp hv (h.closed i) hs
      ((hp.small hx (line_card m).le).mono hb) (line_bound h ha i)
    obtain ⟨P₂,J₂,hJ₂,h₂,hr₂⟩ := ih h₁
    have ht : Meets ((Code.snd : Code (Serve m) _).run (height g) (P,PutMask.bits S))
        (PutMask.bits S) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    refine ⟨P₂,J₂,?_,h₂,(seq_meets (pair_meets hr₁ ht) hr₂).weaken
      (by rw [List.length_cons,Nat.succ_mul l.length]; omega) (by omega)⟩
    intro j hj
    obtain ⟨hu,ht⟩ := mem_sdiff.mp (hJ₂ hj)
    obtain ⟨hw,hd⟩ := mem_sdiff.mp (hJ₁ hu)
    refine mem_sdiff.mpr ⟨hw,?_⟩
    rw [in_coords,List.toFinset_cons,mem_insert]
    rintro (rfl|hx)
    · exact hd ((in_coords ..).mpr (h.self _))
    · exact ht ((in_coords ..).mpr hx)


def diagSet : Flow (Mat (Line m) (Line m)) (Mat (Line m) (Line m)) (Finset (Line m)) :=
  (Flow.collectAll fun i => .isZero (get .arg i i)).map List.toFinset

omit [DecidableEq K] in
theorem diag_eq (hp : Chart P J V) (i : Line m) : P i i = 0 ↔ i ∈ J := by
  have he : P *ᵥ Pi.single i 1 = P.col i := by
    ext j
    simp [Matrix.mulVec]
  constructor
  · intro h0
    by_contra hi
    have hz := hp.fixes (Pi.single i 1) (fun j hj =>
      Pi.single_eq_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _)
    rw [he] at hz
    have hh := congrFun hz i
    rw [Pi.single_eq_same] at hh
    exact one_ne_zero (hh.symm.trans h0)
  · intro hi
    have hh := hp.clear (Pi.single i 1) _ hi
    rw [he] at hh
    exact hh

theorem diagSet_ok (g : Gauge K) (hp : Chart P J V) :
    Flow.Holds diagSet (height g) P P J (m*2*7) 0 := by
  have h₀ : Reads g Code.arg P P 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht (i : Line m) : Tests (.isZero (get .arg i i)) (height g) P (i ∈ J) 5 0 :=
    (Tests.zero (get_meets i i h₀)).iff (diag_eq hp i)
  have hr := (Flow.collectAll_spec ht).map List.toFinset
  rw [Flow.orderedPart_finset,line_card] at hr
  exact hr

def align (e : Scheme n w H D) (p : Zones (Fin m)) (S : Finset (Line m)) :
    Flow (Mat (Line m) (Line m)) (Mat (Line m) (Line m)) (Finset (Line m)) :=
  (Flow.exec (.keep (PutMask.buildSet S) (e.service p (Online.ordered Finset.univ))) ()).bind fun _ => diagSet

def alignCost (m w : ℕ) := m*2*6 + m*(16*w)+m*2*7

theorem align_ok (e : Scheme n w H D) (hp : Chart P J V) (hv : Divided p V)
    (h : p.Valid a) (hs : Seen S V) (ha : a*2 ≤ n)
    (hx : Generated g c V) (hb : chartBound (m*2) c ≤ b) :
    ∃ P' J', J' ⊆ S ∧ Chart P' J' V ∧ Small g b P' ∧
      Flow.Holds (e.align p S) (height g) P P' J' (alignCost m w) (roof n H D b 9) := by
  obtain ⟨P',J',hJ',hP',hr⟩ := e.service_ok hp hv h hs ha hx hb (Online.ordered univ)
  rw [Online.length_ordered,card_univ,Fintype.card_fin] at hr
  have ht := Code.keep_meets (PutMask.buildSet_ok S (height g) (W := Mat (Line m) (Line m)) P) hr
  rw [line_card] at ht
  refine ⟨P',J',?_,hP',(hP'.small hx (line_card m).le).mono hb,
    Flow.Holds.weaken (Flow.Holds.bind (Flow.exec_spec ht ()) (diagSet_ok g hP')) le_rfl
    (by omega)⟩
  intro i hi
  by_contra ht
  exact (mem_sdiff.mp (hJ' (mem_sdiff.mpr ⟨hi,ht⟩))).2 (by simp)

end Scheme
end Rank2.Large
