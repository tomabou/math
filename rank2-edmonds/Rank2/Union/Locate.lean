import Rank2.Online.Address
import Rank2.Internal.AnchorWalk
import Rank2.Union.Find
import Rank2.Union.Code

/-! Explicit normalization, including a canonical root and multiplier
per active coordinate. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}
open Large Large.Flow
variable {A B : Wire} {x : A K} {t : K → ℕ}

variable {p : Fin n → K} {f : Fin n → Fin n} {i j : Line m}
local notation "T" => Line m

def locate (e : T ≃ Fin n) (i : T) : Flow (Node n) (Node n) (Option T) :=
  test (.isZero (atIdx .fst (e i))) (ret none)
    (Flow.seek (fun j => matchesLabel (e i) (e j)) (Online.ordered Finset.univ))

theorem locate_ok (e : T ≃ Fin n) (g : Gauge K) (p : Fin n → K) (f : Fin n → Fin n) (i : T) :
    Holds (locate e i) (height g) (p,f) (p,f) (active e p f i) (4 + (2*m)*24) 0 := by
  have hp : Meets ((atIdx .fst (e i) : Code (Node n) _).run (height g) (p,f)) (p (e i)) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu := first_ok (p:=fun j => p (e j) ≠ 0 ∧ f (e i) = f (e j))
    (fun j => matches_ok g p f (e i) (e j)) (Online.ordered Finset.univ)
  rw [Online.length_ordered,Finset.card_univ,show Fintype.card T = 2*m by simp [Line,mul_comm]] at hu
  unfold locate active
  split
  next he =>
    exact (test_yes (q:=_) ((Tests.zero hp).yes he) (ret_spec none _ _)).weaken (by omega) le_rfl
  next he => exact test_no ((Tests.zero hp).no he) hu

def form (e : T ≃ Fin n) (R : Route m) : Code (Node n) (Flat.Weights m) :=
  .tab fun i => .divide (atIdx .fst (e i)) (atIdx .fst (e (R.root i)))

def locateAll (e : T ≃ Fin n) : Flow (Node n) (Flat.Weights m) (Route m) :=
  ((Locate.walk e (locate e) (Online.ordered Finset.univ)).pre (Locate.begin e)).post
    (fun _ => Locate.finish e)

theorem locateAll_ok (e : T ≃ Fin n) (hp : Stage.Bounded g h p) (f : Fin n → Fin n) :
    Holds (locateAll e) (height g) (p,f)
      (normalize (plan (active e p f)) (p ∘ e)).wt (plan (active e p f))
        (2*m*(19+2*m*24)) (h+h+3) := by
  have hw := Locate.walk_ok e (Q:=locate e) (s:=active e p f)
    (fun i => locate_ok e g p f i) (Online.ordered Finset.univ)
  rw [Locate.all,Online.length_ordered,Finset.card_univ,
    show Fintype.card T = 2*m by simp [Line,mul_comm]] at hw
  have hx := (hw.pre (Locate.begin_ok e g (p,f))).post
    (f:=fun _ => Locate.finish e) (Locate.finish_ok e hp f (plan (active e p f))).run
  exact hx.weaken (by ring_nf;omega) (by omega)

omit [DecidableEq K] in
theorem on_shape {M : Matrix I T K} (e : T ≃ Fin n)
    (hs : Shape (Mᵀ.submatrix e.symm id) p f) :
    Shape Mᵀ (p ∘ e) (e.symm ∘ f ∘ e) where
  zero i := by simpa using hs.zero (e i)
  rel i j c hc := by simpa using hs.rel (e i) (e j) c hc

end Rank2.Keys
