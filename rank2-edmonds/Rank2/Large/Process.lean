import Rank2.Large.Shelf
import Rank2.Large.Judge

/-! The per-group operation of a complete forward level. Only rows
proved independent modulo the current history are broadcast. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Code Run Polynomial Bank Residual

structure LevelKernels (d m a s : ℕ) (U : Type) [Fintype U] where
  n : ℕ
  w : ℕ
  H : ℕ
  D : ℕ
  N : ℕ
  wide : ℕ
  t : ℕ
  c : ℕ
  r : ℕ
  P : ℕ[X]
  tester : Tester d m r P
  compact : Scheme n w H D
  product : MM.Product (Line m) U (Fin s)
  unit : Line m → U
  hi : a*2 ≤ n
  lo : n ≤ wide
  outer : wide ≤ N

namespace LevelKernels
variable {d m a b h l s f v : ℕ} {K J I T U B : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype T] [Online.Address T] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [DecidableEq T] [DecidableEq U] [DecidableEq B]
  {g : Gauge K} {z : Fin d → K} {p : Zones (Fin m)} {e : Epoch m J K}
  {G : Finset (Fin m)} {C Z : Matrix (Line m) (Line m) K}
  {L : Matrix I (Line m) K} {i : Fin m} {A : Matrix (Line G.card) T K} {t : T → Option (Fin m)}
  {x y : Shelf B U K m s} {S : B → Finset U} {R : Matrix (Line m) U K}
  {u : LevelKernels d m a s U}

structure Ready (u : LevelKernels d m a s U) (g : Gauge K) (b v : ℕ)
    (z : Fin d → K) (R : Matrix (Line m) U K) : Prop where
  alphabet : Stage.Alphabet g b z
  limits : Limits u.product g R u.N v u.t u.c
  unit : ∀ i, R.col (u.unit i) = (1 : Matrix (Line m) (Line m) K).col i
  bound : 2 ≤ v

abbrev Labels (B : Type) (m : ℕ) := B → Finset (Line m)

def process (u : LevelKernels d m a s U) (i : Fin m)
    (G : Finset (Fin m)) (I T : Type) [Fintype I] [Online.Address I] [Fintype T] [Online.Address T] [DecidableEq T]
    (J : Labels B m) :
    Flow (Both (Layer B U m s) (MarkedTask d m G.card I T)) (Layer B U m s)
      (Labels B m × Option I) :=
  ((judge u.tester u.compact i G I T).right _).bind fun
    | some k => .exec .fst (J,some k)
    | none => (send u.compact u.product u.unit G (Line G.card) J).map fun J' => (J',none)

def groupCost (u : LevelKernels d m a s U) (f k : ℕ) :=
  Review.cost u.r u.n u.wide f u.w + 3 + (12*u.w + k*4)

def groupPeak (u : LevelKernels d m a s U) (b h v : ℕ) :=
  max (judgeH u.P d b h u.n u.wide u.H u.D) (sendH u.N u.n u.H u.D u.c v)

def Checked (p : Zones (Fin m)) (e : Epoch m J K) (C Z : Matrix (Line m) (Line m) K)
    (L : Matrix I (Line m) K) (V : Submodule K (Line m → K)) (i : Fin m) : Option I → Prop
  | none => Credit p C e.rhs Z L V i
  | some k => Fails p i k e C Z L

omit [DecidableEq U] [Online.Address J] [Online.Address U] in
theorem process_ok (hs : Reach.Structure) (hr : u.Ready g b v z R)
    (h₀ : Survey a p e C Z L) (hx : x.Ready g u.N v R p S) (hx' : Recorded e x.V)
    (hg : G = p.group i) (hc : Sourced p G C e.rhs Z A t)
    (hl : Small g l (L*(axis K G)ᵀ)) (hm : Small g h (localM G C)) (ha : Small g h A)
    (hh : 2 ≤ l) (hℓ : l ≤ h) (hv : Scheme.freshBound u.n l ≤ v)
    (ht : Fintype.card T ≤ u.wide) (hi : Fintype.card I ≤ f) :
    ∃ y : Shelf B U K m s, ∃ o,
      x.Grows y ∧ y.Ready g u.N v R p S ∧ Recorded e y.V ∧ Checked p e C Z L y.V i o ∧
      Flow.Holds (u.process i G I T x.J) (height g)
        (x.tape,(L*(axis K G)ᵀ,z,localM G C,A),PutMask.bits p.active) y.tape (y.J,o)
        (u.groupCost f (Fintype.card B) + Shelf.tally u.N u.t a S S x y)
        (u.groupPeak b h v) := by
  obtain ⟨X,o,ho,hw⟩ := h₀.judge_ok u.tester u.compact hs hr.alphabet hg hc hl hm ha
    hh hℓ u.hi u.lo ht hi
  unfold process
  cases o with
  | some k =>
    have hf : Meets ((Code.fst : Code (Both (Layer B U m s) (Review.Output G.card)) _).run
        (height g) (x.tape,X)) x.tape 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    refine ⟨x,some k,.refl _,hx,hx',ho,Flow.Holds.weaken
      (Flow.Holds.bind (hw.right x.tape) (Flow.exec_spec hf _)) ?_ ?_⟩
    · unfold groupCost; omega
    · unfold groupPeak; omega
  | none =>
    obtain ⟨hX,h₁,h₂⟩ := ho
    obtain ⟨J',T',P',hj,hy,hsend⟩ := send_ok u.compact hr.limits hx hr.unit h₀.valid i
      hg (hX.mono hv) (u.hi.trans (u.lo.trans u.outer)) u.hi (by rw [hg]; exact line_bound h₀.valid u.hi i)
      hr.bound
    let y : Shelf B U K m s := ⟨x.V ⊔ pushSpace G X,J',T',P'⟩
    refine ⟨y,none,⟨le_sup_left,hj⟩,hy,hx'.add h₁,h₂.grow le_sup_right,
      Flow.Holds.weaken (Flow.Holds.bind (hw.right x.tape)
        (hsend.map (fun J' => (J',none)))) ?_ le_rfl⟩
    simp only [groupCost,Shelf.tally,y,Nat.add_assoc]
    exact le_rfl

end LevelKernels
end Rank2.Large
