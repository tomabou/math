import Rank2.Reduce.After

/-! Public interface to the reusable local solver. The continuation
receives the next memory, the center, and the annihilator equations.
The charge is paid once for the total execution, including this call's
only transfer of the continuation. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open Forest Internal Code Elim
namespace Square
variable {h t r G N b₀ : ℕ} {g : Gauge K} [DecidableEq K]
    {Y Y' : Memory m p} {H L : ℕ[X]} {R R' : EntryTable m p K}
    {u₀ u' : Probe p K} {C' : Mid m K} {z : Fin d → K}
variable {f : Frame m p} {a : Fast.Labels d (2*m)} {j : Station.Project m p}
  {l uW : ℕ} {P₀ : ℕ[X]} {A₀ A₁ : Wire}

abbrev Next (m p : ℕ) (A B : Wire) :=
  Memory m p → Route m → Code (Both A (Answer m p)) B

def Serves (Y : Memory m p) (D ε : ℝ) (P : ℕ[X]) (k : Next m p A₀ A₁)
    (c : Code (Both A₀ (Station.Input d m p)) A₁) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (B : Mid m K) (R : EntryTable m p K) (x : Fin m → K) (u : Probe p K)
    (e : A₀ K) (Q : A₁ K → Prop) (W H : ℕ),
    Stage.Alphabet g h z → Small g h B → Small g h R → Held g h Y B R x u →
    (∀ (Y' : Memory m p) (y : Fin m → K) (v : Probe p K) (F : Flat m K),
      Answered g h (P.eval (h+d+m)) Y Y' B R y v F →
      ∃ l : ℕ, (l:ℝ) + Station.charge D ε Y Y' ≤ (W:ℝ) ∧
        Runs g (k Y' F.toRoute) (e,(y,v),F.wt) Q l H) →
    Runs g c (e,z,B,R,x,u) Q W (max (P.eval (h+d+m)) H)

def Speed (ε : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ (d m p : ℕ), c*width m^2 ≤ d → p ≤ 4*width m →
    ∀ (A B : Wire) (Y : Memory m p) (k : Next m p A B),
      ∃ q : Code (Both A (Station.Input d m p)) B, Serves Y D ε P k q

abbrev Bucket (A : Wire) (d m : ℕ) := Both A (Both (Point d) (Full m))

def send (A : Wire) (d : ℕ) (f : Frame m p) :
    Code (Both A (Station.Input d m p)) (Both (Bucket A d m) (Station.Input d m p)) :=
  .pair (.pair .fst (.pair (.seq .snd .fst) (.seq .snd (.seq .snd .fst))))
    (.pair (.seq .snd .fst) (.seq (.seq .snd .snd) (change f)))

def group (A : Wire) (d m p : ℕ) :
    Code (Both (Bucket A d m) (Station.Chart m p)) (Both A (Waiting d m p)) :=
  .pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd)

def receive (f : Frame m p) (a : Fast.Labels d (2*m)) (j : ∀ _ : Memory m p, Station.Project m p)
    (k : Next m p A₀ A₁) : Station.Next m p (Bucket A₀ d m) A₁ :=
  fun V => .seq (group A₀ d m p) ((after f a (j V)).compile (k V))

theorem send_ok {e : A₀ K}
    (hc : Cost g (Square.change f) (B,R,x,u₀) (atB B x,atR B R x,x,u₀) w h) :
    Meets ((send A₀ d f).run (height g) (e,z,B,R,x,u₀))
      ((e,z,B),z,atB B x,atR B R x,x,u₀) w h := by
  have hr := hc.run
  refine ⟨?_,?_,?_⟩
  · simp only [send,Code.run,Run.bind,Run.pure,hr.1]
  · simpa [send,Code.run,Run.bind,Run.pure] using hr.2.1
  · simpa [send,Code.run,Run.bind,Run.pure] using hr.2.2

variable {j₀ : Memory m p → Station.Project m p} {k₀ : Next m p A₀ A₁}
  {e₀ : A₀ K} {Q₀ : A₁ K → Prop} {F₀ : Flat m K} {v₀ h₀ : ℕ}

theorem receive_ok
    (hc : Large.Flow.Holds (after f a (j₀ Y')) (height g) ((z,B),C',R',y,u') ((y,u'),F₀.wt)
      F₀.toRoute w h)
    (hk : Runs g (k₀ Y' F₀.toRoute) (e₀,(y,u'),F₀.wt) Q₀ v₀ h₀) :
    Runs g (receive f a j₀ k₀ Y') ((e₀,z,B),C',R',y,u') Q₀ (w+v₀) (max h h₀) := by
  obtain ⟨u,hu,hv⟩ := hk
  have hq : Meets ((group A₀ d m p).run (height g) ((e₀,z,B),C',R',y,u'))
      (e₀,(z,B),C',R',y,u') 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨u,by simpa only [Nat.zero_add,Nat.zero_max,receive] using
    Code.seq_meets hq (hc e₀ (k₀ Y') hu),hv⟩

end Square
end Rank2.Local
