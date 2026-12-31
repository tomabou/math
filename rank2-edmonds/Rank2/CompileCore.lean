import Rank2.Compression
import Rank2.Gauss

/-! Costed compression using three elimination shapes and six multiplication
shapes. All repeated calls are charged, including repeated calls to the
deterministic elimination algorithm. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Run Code Elim MM

variable {I J T K : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
    {n b H G w t : ℕ}

def solveH (n G b : ℕ) := b + limit (4*n) b G + invH n b

theorem solve_expr {W : Wire} [DecidableEq K] {g : Gauge K} {x : W K}
    {m : Code W (Mat I J)} {p : Solve I J} {A : Matrix I J K}
    (hm : Expr g m x A w b) (hp : Gauss p t (4*n) G) (hi : Fintype.card I ≤ n) :
    ∃ (r : ℕ) (P : Matrix J I K), Pivot A r P ∧
      Meets (((m.seq p).seq .fst).run (height g) x) r (w+t) (solveH n G b) ∧
      Expr g ((m.seq p).seq .snd) x P (w+t) (solveH n G b) := by
  obtain ⟨r,P,hr,hP⟩ := hp K g b A hm.2
  have hs := hm.1
  unfold Reads at hs
  have h := seq_meets hs hr
  have h₁ : Meets ((Code.fst : Code (Answer I J) _).run (height g) (r,P)) r 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd : Code (Answer I J) _).run (height g) (r,P)) P 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨r,P,hP,(seq_meets h h₁).weaken (by omega) (by unfold solveH; omega),
    (seq_meets h h₂).weaken (by omega) (by unfold solveH; omega),
    (hP.small hm.2 hi).mono (by unfold solveH; omega)⟩

namespace Compress

abbrev Dense (I J T : Type) := Both (Mat I J) (Both (Mat I T) (Mat T J))
abbrev Buffer (T : Type) := Both (Mat T T) (Both (Mat T T) (Mat T T))
abbrev Reduce (I J T : Type) := Code (Dense I J T) (Both Index (Buffer T))

def Core.buf (B : Core T K) : Buffer T K := (B.D,B.E,B.Z)

def Core.Small (B : Core T K) (g : Gauge K) (b : ℕ) : Prop :=
  Rank2.Small g b B.D ∧ Rank2.Small g b B.E ∧ Rank2.Small g b B.Z

structure Parts (I J T : Type) where
  a : Solve I J
  l : Solve I T
  v : Solve T J
  pu : Product J T I
  apu : Product I T J
  vp : Product T I J
  vpa : Product T J I
  ql : Product T T I
  rw : Product T T J

structure Ready (k : Parts I J T) (n w t H G : ℕ) : Prop where
  hn : 0 < n
  hi : Fintype.card I ≤ n
  hj : Fintype.card J ≤ n
  ht : Fintype.card T ≤ n
  a : Gauss k.a t (4*n) G
  l : Gauss k.l t (4*n) G
  v : Gauss k.v t (4*n) G
  pu : MM.Valid k.pu w H
  apu : MM.Valid k.apu w H
  vp : MM.Valid k.vp w H
  vpa : MM.Valid k.vpa w H
  ql : MM.Valid k.ql w H
  rw : MM.Valid k.rw w H

def prepare (k : Parts I J T) : Reduce I J T :=
  let a : Code (Dense I J T) (Mat I J) := .fst
  let u : Code (Dense I J T) (Mat I T) := .seq .snd .fst
  let v : Code (Dense I J T) (Mat T J) := .seq .snd .snd
  let p := (a.seq k.a).seq .snd
  let l := call .minusM u (call k.apu a (call k.pu p u))
  let r := call .minusM v (call k.vpa (call k.vp v p) a)
  let d := call k.ql ((l.seq k.l).seq .snd) l
  let e := call k.rw r ((r.seq k.v).seq .snd)
  let z := call k.rw v (call k.pu p u)
  .pair ((a.seq k.a).seq .fst) (.pair d (.pair e z))

def prepareW (n w t : ℕ) := 8*t + 12*w + 52*(n*n)

def leftH (n H G b : ℕ) := b + prodH n H b (prodH n H (solveH n G b) b) + 3
def rightH (n H G b : ℕ) := b + prodH n H (prodH n H b (solveH n G b)) b + 3
def prepareH (n H G b : ℕ) :=
  solveH n G b +
  prodH n H (solveH n G (leftH n H G b)) (leftH n H G b) +
  prodH n H (rightH n H G b) (solveH n G (rightH n H G b)) +
  prodH n H b (prodH n H (solveH n G b) b)

variable [DecidableEq T]

def Compressed (p : Reduce I J T) (n w H G : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (A : Matrix I J K) (U : Matrix I T K) (V : Matrix T J K),
    Small g b A → Small g b U → Small g b V →
    ∃ B : Core T K,
      Meets (p.run (height g) (A,U,V)) (A.rank,B.buf) w (prepareH n H G b) ∧
      B.Small g (prepareH n H G b) ∧ Universal A U V A.rank B


theorem prepare_correct {k : Parts I J T} (h : Ready k n w t H G) :
    Compressed (prepare k) n (prepareW n w t) H G := by
  intro K _ _ g b A U V ha hu hv
  let x : Dense I J T K := (A,U,V)
  have ha' : Expr g Code.fst x A 0 b := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha⟩
  have hu' : Expr g (Code.snd.seq .fst) x U 0 b := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hu⟩
  have hv' : Expr g (Code.snd.seq .snd) x V 0 b := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hv⟩
  obtain ⟨r,P,hA,hr,hp⟩ := solve_expr ha' h.a h.hi
  have pu := hp.mul hu' h.pu h.hj h.hi h.ht
  have vl := hv'.mul hp h.vp h.ht h.hj h.hi
  have hl := hu'.sub (ha'.mul pu h.apu h.hi h.hj h.ht) h.hn h.hi h.ht
  have hm := hv'.sub (vl.mul ha' h.vpa h.ht h.hi h.hj) h.hn h.ht h.hj
  obtain ⟨l,Q,hL,_,hq⟩ := solve_expr hl h.l h.hi
  obtain ⟨z,W,hR,_,hw⟩ := solve_expr hm h.v h.ht
  have hd := hq.mul hl h.ql h.ht h.hi h.ht
  have he := hm.mul hw h.rw h.ht h.hj h.ht
  have hz := hv'.mul pu h.rw h.ht h.hj h.ht
  rw [hA.rank]
  refine ⟨_,?_,?_,universal hA hL hR⟩
  · obtain ⟨hd',_⟩ := hd
    obtain ⟨he',_⟩ := he
    obtain ⟨hz',_⟩ := hz
    unfold Reads at hd' he' hz'
    exact (pair_meets hr (pair_meets hd' (pair_meets he' hz'))).weaken
      (by unfold prepareW; omega) (by unfold prepareH leftH rightH; omega)
  · unfold Core.Small
    exact ⟨hd.2.mono (by unfold prepareH leftH; omega),
      he.2.mono (by unfold prepareH rightH; omega),hz.2.mono (by unfold prepareH; omega)⟩

end Compress
end Rank2
