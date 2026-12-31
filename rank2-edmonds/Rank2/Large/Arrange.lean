import Rank2.Large.Background

/-! Per-batch resources and access to the measured left endpoint.
The chart is recalibrated to the current batch's allowed pivots,
then the selected columns are used by a single dense evaluation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Bank LevelKernels Scheme

variable {d m a b h l s f v n w H G : ℕ} {I J K O T : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype T] [Online.Address T] [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {z : Fin d → K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {D : Finset (Fin m)}
  {E F : Finset (Line m)} {U : Finset J} {P Z : Matrix (Line m) (Line m) K}
  {L : Matrix O (Line m) K} {u : LevelKernels d m a s T}

structure Capacity (u : LevelKernels d m a s T) (n w : ℕ) (p : Zones (Fin m)) (e : Epoch m J K)
    (x : Snapshot α K) (Z : Matrix (Line m) (Line m) K) (L : Matrix O (Line m) K)
    (g : Gauge K) (f h l v : ℕ) : Prop where
  snapshot : x.Ready g h n
  survey : Survey a p e x.center Z L
  right : e.rhs = x.right
  low : Small g l L
  two : 2 ≤ l
  small : l ≤ h
  short : Scheme.freshBound u.n l ≤ v
  chart : chartBound (m*2) v ≤ h
  height : Fintype.card O ≤ f
  bound : n+n ≤ u.wide
  group : a*2 ≤ n
  price : Deck.price n (a*2) 4 ≤ w

structure Room (n : ℕ) (p : Zones (Fin m)) (α : Site m I J)
    (D : Finset (Fin m)) (U : Finset J) : Prop where
  cover : Fintype.card (covered p D) ≤ n
  limit : expandedRows (covered p D) α ≤ n
  right : Fintype.card U ≤ n

abbrev Job (α : Site m I J) (d : ℕ) (O : Type) :=
  Both (Mat O (Line m)) (Both (Point d) α.Source)

def Snapshot.job (x : Snapshot α K) (L : Matrix O (Line m) K) (z : Fin d → K)
    (P : Matrix (Line m) (Line m) K) : α.Job d O K := (L,z,x.frame,P)

def arrange (u : LevelKernels d m a s T) (α : Site m I J) (p : Zones (Fin m))
    (F : Finset (Line m)) (O : Type) :
    Flow (α.Job d O) (α.Job d O) (Finset (Line m)) :=
  (((align u.compact p F).right α.Frame).right (Point d)).right _

def build (k : Scheme n w H G) (α : Site m I J) (p : Zones (Fin m))
    (A : Finset (Line m)) (E : Finset (Line m)) (U : Finset J) :
    Code (α.Job d O) (BatchInput d O A E U) :=
  .pair .fst (.pair (.seq .snd .fst)
    (.seq (.seq .snd .snd) (make k α p A E U)))

omit [Online.Address I] [Online.Address J] [Online.Address O] [Online.Address T] in
theorem arrange_ok (hf : Capacity u n w p e x Z L g f h l v)
    (hb : Background p x (covered p D) F P Z g v)
    (hr : Seen U (space x.Rᵀ (covered p D ∪ α.W))) (hs : Room n p α D U) (z : Fin d → K) :
    ∃ P', ∃ E : Finset (Line m), Small g h P' ∧ Fintype.card E ≤ n ∧
      Coverage p x (covered p D) E U P' Z ∧
      Flow.Holds (arrange u α p F O) (height g) (x.job L z P) (x.job L z P') E
        (alignmentCost m u.w) (roof u.n u.H u.D h 9) := by
  obtain ⟨P',E,hP,hE,hc,hw⟩ := align_ok u.compact hf.survey.valid u.hi hf.snapshot hr hb hf.chart
  exact ⟨P',E,hP,hE.trans hs.limit,hc,
    ((hw.right (C := α.Frame) x.frame).right (C := Point d) z).right (C := Mat O (Line m)) L⟩

set_option maxHeartbeats 500000 in
omit [Online.Address O] [Online.Address T] in
theorem build_ok (k : Scheme n w H G) (hf : Capacity u n w p e x Z L g f h l v)
    (hs : Room n p α D U) (z : Fin d → K)
    (hP : Small g h P) (he : Fintype.card E ≤ n)
    (hc : Coverage p x (covered p D) E U P Z) :
    Prepared u p e x D E U P Z L g f (roof n H G h 21) l v ∧
      Meets ((build k α p (covered p D) E U).run (height g) (x.job L z P))
        (x.input L z (covered p D) E U P) (50*w) (roof n H G h 21) := by
  obtain ⟨F,hF⟩ := hc.chart
  obtain ⟨h₁,h₂⟩ := make_ok k hf.snapshot hf.survey.valid hF hc.split hP hs.cover he hs.right
    hf.group hf.price
  have h₃ : Reads g (Code.fst : Code (α.Job d O) _) (x.job L z P) L 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₄ : Meets ((Code.seq .snd .fst : Code (α.Job d O) _).run (height g) (x.job L z P))
      z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₅ : Meets ((Code.seq .snd .snd : Code (α.Job d O) _).run (height g) (x.job L z P))
      (x.frame,P) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh : h ≤ roof n H G h 21 := roof_mono n H G h (Nat.zero_le 21)
  refine ⟨⟨hf.survey,hf.right,hc,h₁,hf.low,hf.two,hf.small.trans hh,hf.short,?_,hf.height,
      hs.cover.trans ((Nat.le_add_right _ _).trans hf.bound)⟩,
    (pair_meets h₃ (pair_meets h₄ (seq_meets h₅ h₂))).weaken (by omega) (by omega)⟩
  rw [Fintype.card_sum]
  exact (Nat.add_le_add hs.right he).trans hf.bound

end Rank2.Large.Site
