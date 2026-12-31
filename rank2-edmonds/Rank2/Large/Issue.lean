import Rank2.Large.Order
import Rank2.Large.Arrange
import Rank2.Large.Upload

/-! One entire batch in the forward pass. Its fixed matrix work
is independent of the number of original labels assigned to it. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Bank LevelKernels Scheme

variable {d m a b h l s f v n w H G : ℕ} {I J K O B T : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype B] [Online.Address B] [Fintype T] [Online.Address T]
  [DecidableEq B] [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {z : Fin d → K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {D : Finset (Fin m)}
  {E F : Finset (Line m)} {U : Finset J} {P Z : Matrix (Line m) (Line m) K}
  {L : Matrix O (Line m) K} {u : LevelKernels d m a s T}
  {y : Shelf B T K m s} {S : B → Finset T} {R : Matrix (Line m) T K}

def submit (k : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (p : Zones (Fin m)) (D : Finset (Fin m)) (E : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Online.Address O] (J₀ : Labels B m) (A : Finset (Line m)) :
    Flow (Both (Layer B T m s) (α.Job d O)) (Layer B T m s) (BatchStatus B m O) :=
  ((requests u p D E U O A (Online.ordered univ) J₀).pre
    (.pair .fst (.pair (.seq .snd (build k α p A E U)) (PutMask.buildSet p.active)))).post fun _ => .fst

def issue (k : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (p : Zones (Fin m)) (D : Finset (Fin m)) (F : Finset (Line m)) (U : Finset J)
    (O : Type) [Fintype O] [Online.Address O] (J₀ : Labels B m) :
    Flow (Both (Layer B T m s) (α.Job d O)) (Layer B T m s) (BatchStatus B m O) :=
  ((arrange u α p F O).right _).bind fun E =>
    (upload p D).bind (submit k u α p D E U O J₀)

def issuePrice (u : LevelKernels d m a s T) (w : ℕ) :=
  alignmentCost m u.w + 50*w + uploadCost m a + m*6

def blockPeak (u : LevelKernels d m a s T) (b h v n H G : ℕ) :=
  let v' := roof n H G h 21
  roof u.n u.H u.D h 9 + v' + requestPeak u b v' v

set_option maxHeartbeats 600000 in

omit [Online.Address T] in
theorem issue_ok (k : Scheme n w H G) (hs : Reach.Structure) (hr : u.Ready g b v z R)
    (hf : Capacity u n w p e x Z L g f h l v)
    (hb : Background p x (covered p D) F P Z g v)
    (hu : Seen U (space x.Rᵀ (covered p D ∪ α.W))) (hd : Room n p α D U)
    (hy : y.Ready g u.N v R p S) (hy' : Recorded e y.V) :
    ∃ y' : Shelf B T K m s, ∃ o,
      y.Grows y' ∧ y'.Ready g u.N v R p S ∧ Recorded e y'.V ∧
      Reviewed p e x.center Z L y'.V D o ∧
      Flow.Holds (issue k u α p D F U O y.J) (height g)
        (y.tape,x.job L z P) y'.tape (y'.J,o)
        (issuePrice u w + D.card*requestCost u f (Fintype.card B) + Shelf.tally u.N u.t a S S y y')
        (blockPeak u b h v n H G) := by
  obtain ⟨P',E,hP,hE,hc,h₁⟩ := arrange_ok hf hb hu hd z
  obtain ⟨hp,h₂⟩ := build_ok k hf hd z hP hE hc
  obtain ⟨y',o,hg,hy₁,hy₂,ht,h₃⟩ := requests_ok hs hr hp hy hy' (Online.ordered univ)
  rw [labels_all] at ht
  rw [Online.length_ordered,card_univ,Fintype.card_coe] at h₃
  have h₄ : Meets ((Code.fst : Code (Both (Layer B T m s) (α.Job d O)) _).run (height g)
      (y.tape,x.job L z P')) y.tape 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₅ : Meets ((Code.snd : Code (Both (Layer B T m s) (α.Job d O)) _).run (height g)
      (y.tape,x.job L z P')) (x.job L z P') 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hb' := PutMask.buildSet_ok p.active (height g) (W := Both (Layer B T m s) (α.Job d O))
    (y.tape,x.job L z P')
  rw [Fintype.card_fin] at hb'
  have h₆ := (h₃.pre (pair_meets h₄ (pair_meets (seq_meets h₅ h₂) hb'))).post (f := fun _ => .fst)
    (z := y'.tape) (t := 0) (b := 0) ⟨rfl,le_rfl,le_rfl⟩
  have hu' := upload_ok hf.survey.valid D (height g) (W := Both (Layer B T m s) (α.Job d O))
    (y.tape,x.job L z P')
  have hh := Flow.Holds.bind (h₁.right (C := Layer B T m s) y.tape)
    (f := fun E => (upload p D).bind (submit k u α p D E U O y.J))
    (hu'.bind (f := submit k u α p D E U O y.J) h₆)
  exact ⟨y',o,hg,hy₁,hy₂,ht,hh.weaken (by unfold issuePrice; omega)
    (by dsimp only [blockPeak]; omega)⟩

end Rank2.Large.Site
