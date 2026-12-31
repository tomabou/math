import Rank2.Forest.Depart

/-! A sequence of zero-gain numerical displacements still lies
in the original resolvent chart. This fact both joins the numerical
certificates and prevents multiplicative height growth. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Transfer Pencil Circuit Meso.Delay

variable {m n p c u h d : ℕ} {K : Type} [Field K]
    {L L' L'' : Matrix (Fin n) (Line m) K} {C C' C'' S W : Mid m K}
    {R R' R'' : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x y t : Fin m → K}

def Quiet (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) (y : Fin m → K)
    (L' : Matrix (Fin n) (Line m) K) (C' : Mid m K) (R' : EntryTable m p K) :=
  ∃ S, Resolves C (scales (y-x)) S ∧ L*S*R = 0 ∧
    L' = moveL C S L ∧ C' = advance C S ∧ R' = moveR C S R

def combine (C S W : Mid m K) := S + (W + S*C*W + W*C*S + S*C*W*C*S)

theorem shifted (hs : Resolves C (scales (y-x)) S)
    (hw : Resolves (advance C S) (scales (t-y)) W) :
    Resolves C (scales (t-x)) (combine C S W) := by
  have hc := hs.compose hw
  rw [←scales_add,show y-x+(t-y) = t-x by abel] at hc
  exact hc

theorem combined (L : Matrix (Fin n) (Line m) K) (C S W : Mid m K) (R : EntryTable m p K) :
    moveL (advance C S) W (moveL C S L) = moveL C (combine C S W) L ∧
    advance (advance C S) W = advance C (combine C S W) ∧
    moveR (advance C S) W (moveR C S R) = moveR C (combine C S W) R := by
  simp only [moveL,moveR,advance,combine,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  exact ⟨by abel,by abel,by abel⟩

namespace Quiet

theorem self (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) : Quiet x L C R x L C R := by
  refine ⟨0,?_,by simp,by simp [moveL],by simp [advance],by simp [moveR]⟩
  rw [sub_self,show scales (0 : Fin m → K) = 0 by simp [scales]]
  exact Transfer.zero _

theorem join (ha : Quiet x L C R y L' C' R') (hb : Quiet y L' C' R' t L'' C'' R'') :
    Quiet x L C R t L'' C'' R'' := by
  obtain ⟨S,hS,h,rfl,rfl,rfl⟩ := ha
  obtain ⟨W,hW,h',rfl,rfl,rfl⟩ := hb
  exact ⟨_,shifted hS hW,by rw [combine,move_transfer,h,h',zero_add],combined L C S W R⟩

theorem gain (ha : Quiet x L C R y L' C' R') (hb : Badge.Increased C' L' R' y t) :
    Badge.Increased C L R x t := by
  obtain ⟨S,hS,h,rfl,rfl,rfl⟩ := ha
  obtain ⟨W,hW,hw⟩ := hb
  exact ⟨_,shifted hS hW,by rw [combine,move_transfer,h,zero_add];exact hw⟩

end Quiet

def Roof (g : Gauge K) (u h : ℕ) (x : Fin m → K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) :=
  ∀ (y : Fin m → K) (L' : Matrix (Fin n) (Line m) K) (C' : Mid m K)
    (R' : EntryTable m p K), Quiet x L C R y L' C' R' → Stage.Bounded g u y →
      Dense g h L' C' R'

theorem Roof.move (hr : Roof g u h x L C R) (ha : Quiet x L C R y L' C' R') :
    Roof g u h y L' C' R' :=
  fun _ _ _ _ hb => hr _ _ _ _ (ha.join hb)

theorem Profile.move (hp : Profile g c u h z x L C R)
    (hr : Roof g u h x L C R) (ha : Quiet x L C R y L' C' R') (hy : Stage.Bounded g u y) :
    Profile g c u h z y L' C' R' :=
  ⟨hp.alphabet,hy,hr _ _ _ _ ha hy,hp.first,hp.bound,hp.cover⟩

def rawH (m c u h : ℕ) :=
  (m+1)*(2*c+7) + ceilingH (4*width m) h u

theorem start_roof (j : Design m n p)
    (hp : Dense g h L C R) (hx : Stage.Bounded g h x) (u c : ℕ) :
    Roof g u (rawH m c u h) x L C R := by
  have hw : Fintype.card (Line m) ≤ 4*width m := by simp [Line,width];omega
  have hn : Fintype.card (Fin n) ≤ 4*width m := by simpa using j.left
  have ht : Fintype.card (Fin p) ≤ 4*width m := by simpa using j.right
  have he : shiftH (4*width m) h u ≤ rawH m c u h :=
    (Nat.le_add_left ..).trans (Nat.le_add_left ..)
  rintro y _ _ _ ⟨S,hS,_,rfl,rfl,rfl⟩ hy
  have hs := aligned_size (P := Board.place C R (0 : Probe p K) 0) hx hy hp.core hw hS
  have hf := hp.core.mul hs hw hw hw
  have hl := (hp.left.mul hs hn hw hw).mul hp.core hn hw hw
  have hc := hf.mul hp.core hw hw hw
  have hr := hf.mul hp.right hw hw ht
  exact ⟨fun i j => (height_add (hp.left i j) (hl i j)).trans he,
    fun i j => (height_add (hp.core i j) (hc i j)).trans he,
    fun i j => (height_add (hp.right i j) (hr i j)).trans he⟩

end Rank2.Forest.Epoch
