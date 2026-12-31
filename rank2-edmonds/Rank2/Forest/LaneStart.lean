import Rank2.Forest.Registers
import Rank2.Meso.Initialize

/-! Empty normalized spaces and empty pivot panels when the initial
primary test succeeded. The archive may already be nonempty. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Start
open Internal Space Meso.Delay Code Run

variable {m n p c h t b : ℕ} {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {B : Berth m p} {r : EntranceLog n B}
    {A : Wire} {a : A K} {M : Held m n p 0 K} {single : Bool}

def lane (r : EntranceLog n B) : Lane m p where
  origin := r.home.state
  berth := r.home
  book := r.archive
  tracks := Tracks.beginAt r.home.state
  spent := 0
  delay := 0
  I := Fin 0
  J := Fin 0
  e := Fin.elim0
  r := Fin.elim0
  cover := Curtain.plain r.home.state Fin.elim0

theorem fits (r : EntranceLog n B) (b : ℕ) : (lane r).Fits b := by
  exact ⟨Nat.zero_le _,le_rfl,(Fintype.card_fin 0).le,(Fintype.card_fin 0).le⟩

def spool (r : EntranceLog n B) (C : Mid m K) (R : EntryTable m p K)
    (v : Probe p K) (M : Held m n p 0 K) : Spool (lane r) n K :=
  ⟨M,C,R,v,0,0,(false,false)⟩

theorem valid (hr : r.Valid g c L C R v) (hn : r.first = none)
    (hb : Base g t M L C R) (hx : Small g h R)
    (ha : Small g h (C*r.home.state.forest.Q C (R*v))) :
    Valid (lane r) single g c t h L C R v (spool r C R v M) := by
  have hf := hr.result
  rw [hn,Sight.Primary] at hf
  refine ⟨hr.safe,hb,⟨hr.old,hr.full,hr.valid,Tracks.begin_aligned _ _,
    MainSpace.init hf _,?_⟩,Terminals.init _ _ _,?_,ha,hx,
    hr.safe.probe.mono (Rebuild.cap ..),?_,?_,?_⟩
  · exact Matrix.ext fun i => Fin.elim0 i
  · exact Matrix.ext fun i => Fin.elim0 i
  · exact ⟨_,fun i => Fin.elim0 i,Spans.refl _⟩
  · exact ⟨_,fun i => Fin.elim0 i,Spans.refl _⟩
  · exact Curtain.plain_holds single r.home.state (I := Fin 0) Fin.elim0 _ 0 _ _

abbrev Blank (r : EntranceLog n B) :=
  Both (Mat (lane r).I (Line m)) (Both (Mat (lane r).J (Fin p))
    (Both (Cup.Pair n (lane r).Y (lane r).e)
      (Both (Cup.Terminal m (lane r).r) (lane r).cover.wire)))

def empty (A : Wire) (r : EntranceLog n B) : Code A (Blank r) :=
  .pair (.matrix fun _ _ => .lit false)
    (.pair (.matrix fun _ _ => .lit false)
      (.pair (.pair (.matrix fun _ _ => .lit false) (.matrix fun _ _ => .lit false))
        (.pair (.matrix fun _ _ => .lit false) (.pair (.flag false) (.flag false)))))

def blanks (r : EntranceLog n B) (L : Matrix (Fin n) (Line m) K) (C : Mid m K)
    (R : EntryTable m p K) : Blank r K :=
  ((0 : Matrix (Fin 0) (Line m) K),(0 : Matrix (Fin 0) (Fin p) K),
    Cup.pack (lane r).Y (lane r).e L C,Cup.packRight (lane r).r R,false,false)

def emptyW (m n : ℕ) := n*2 + m*2*2 + m*2*2 + 2

theorem empty_ok (g : Gauge K) (a : A K) (r : EntranceLog n B)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K) :
    Meets ((empty A r).run (height g) a) (blanks r L C R) (emptyW m n) 0 := by
  have cols : (Cup.main (lane r).Y (lane r).e).card = 0 :=
    Nat.eq_zero_of_le_zero ((Cup.main_size ..).trans (by rw [(fits r 0).main.eq_zero];simp))
  have term : (Cup.cols (lane r).r).card = 0 :=
    Nat.eq_zero_of_le_zero ((Cup.size _).trans (fits r 0).right)
  have top {I J : Type} [Fintype I] [Fintype J] (hi : Fintype.card I = 0)
      (M : Matrix I J K) :
      Meets ((Code.matrix fun _ _ => .lit false : Code A (Mat I J)).run (height g) a) M 0 0 := by
    have := Fintype.card_eq_zero_iff.mp hi
    exact (matrix_meets (w := 0) (H := 0) (g := g) (x := a) (f := fun _ _ => .lit false)
      (M := M) (fun i => isEmptyElim i)).weaken (by rw [matCost,hi,zero_mul]) le_rfl
  have bot {I J : Type} [Fintype I] [Fintype J] (hj : Fintype.card J = 0)
      (M : Matrix I J K) :
      Meets ((Code.matrix fun _ _ => .lit false : Code A (Mat I J)).run (height g) a) M
        (Fintype.card I*2) 0 := by
    have := Fintype.card_eq_zero_iff.mp hj
    exact (matrix_meets (w := 0) (H := 0) (g := g) (x := a) (f := fun _ _ => .lit false)
      (M := M) (fun _ j => isEmptyElim j)).weaken (by rw [matCost,hj,zero_mul,zero_add]) le_rfl
  have hx : Fintype.card ↥(Cup.main (lane r).Y (lane r).e) = 0 := by
    rw [Fintype.card_coe,cols]
  have hy : Fintype.card ↥(Cup.cols (lane r).r) = 0 := by
    rw [Fintype.card_coe,term]
  have hf : Meets ((Code.flag false : Code A Flag).run (height g) a) false 1 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine (pair_meets (top (Fintype.card_fin 0) _)
    (pair_meets (top (Fintype.card_fin 0) _)
      (pair_meets (pair_meets (bot hx _) (bot hx _))
        (pair_meets (bot hy _) (pair_meets hf hf))))).weaken ?_ le_rfl
  rw [Fintype.card_fin,show Fintype.card (Line m) = m*2 by simp [Line]]
  unfold emptyW
  omega

end Rank2.Forest.Epoch.Start
