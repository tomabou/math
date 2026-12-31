import Rank2.Forest.Dues
import Rank2.OnlineFeed.Position

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace Rank2.Forest.Epoch.Rename
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K I J H : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {A B : Wire} {g : Gauge K}
    {Y : Memory m p} {E : Support m} {e : I → Line m}
    {x : A K} {z : Fin d → K} {a : Fin m → K} {v : Probe p K}
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {l : Spool s n K}


open Rank2.Forest.Frame

/-- Dense row numbers in order of the old, injective addresses. -/
def order (I : Type) [Fintype I] [Online.Address I] : Fin (Fintype.card I) ≃ I :=
  Equiv.ofBijective (OnlineFeed.position (I:=I) rfl)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨OnlineFeed.onto rfl,Fintype.card_fin _⟩)

def inside (q : J ≃ I) (E : Support m) (e : I → Line m) :
    Slots E e ≃ Slots E (e ∘ q) :=
  (q.subtypeEquivOfSubtype (p:=fun i => Space.block E (e i) = true)).symm

def stand (q : J ≃ I) (s : Stand A E e) : Stand A E (e ∘ q) :=
  let v := inside q E e
  ⟨Padding.remap v s.labels,
    fun i j => s.view.left (v.symm i) (v.symm j),
    fun i j => s.view.rows (v.symm i) j⟩

variable [Fintype I] [Fintype J]

theorem columns [DecidableEq H] (q : I ≃ J) (f : Labels I H) :
    Frame.columns (Padding.remap q f) = Frame.columns f := by
  ext t
  rw [column_iff,column_iff]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨q.symm i,?_⟩
    unfold Padding.remap at hi
    cases he : f (q.symm i) <;> simp [he] at hi ⊢
    exact hi
  rintro ⟨i,hi⟩
  exact ⟨q i,by simp [Padding.remap,hi]⟩

def cover (q : J ≃ I) (r : Curtain Y e) : Curtain Y (e ∘ q) :=
  ⟨r.frame,r.pane,fun i => stand q (r.panels i),r.cells⟩

theorem region (q : J ≃ I) (r : Curtain Y e) (i : Option Y.nodes) :
    Canvas.region (cover q r).panels i = Canvas.region r.panels i := by
  cases i with
  | none => simp
  | some i =>
    unfold Canvas.region Canvas.requested
    simp only [Stands.readAt,cover,stand]
    exact congrArg (fun S => Canvas.rectangle (Y.portion (some i)) (Meso.Cache.needs Y S))
      (Rename.columns (inside q (Y.forest.set i) e) (r.panels i).labels)

variable [DecidableEq I] [DecidableEq J] {U : Matrix I (Line m) K}

theorem ready (q : J ≃ I) {r : Stand A E e} (hr : r.Ready g x U h) :
    (stand q r).Ready g x (U.submatrix q id) h := by
  obtain ⟨G,he,hv,hf,ht⟩ := hr
  let w := inside q E e
  refine ⟨Padding.reindex w G,congrArg (Padding.remap w) he,?_,
    Padding.full_reindex w hf,?_,?_⟩
  · exact Padding.valid_reindex w hv
  · exact fun i j => ht.left (w.symm i) (w.symm j)
  exact fun i j => ht.rows (w.symm i) j

theorem holds (q : J ≃ I) {r : Curtain Y e} {y : r.wire K} {b : Bool}
    (hr : Curtain.Holds b r g y U C h) :
    Curtain.Holds b (cover q r) g y (U.submatrix q id) C h := by
  intro hb
  refine ⟨fun i => ready q ((hr hb).1 i),fun i j hj => (hr hb).2 i j ?_⟩
  rw [region] at hj
  exact hj

end Rank2.Forest.Epoch.Rename

