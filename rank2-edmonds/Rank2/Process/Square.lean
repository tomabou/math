import Rank2.Process.Chain
import Rank2.Reduce.Speed

/-! A reusable family of subtree procedures. The one extra unit in
the amortized charge covers rounding the available real budget down
to an integer at a call site. -/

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

open Forest
namespace Square

variable {g : Gauge K} {b h : ℕ} {Y Y' : Memory m p} {R : EntryTable m p K}
    {u₀ u' : Probe p K} {z : Fin d → K} {P₀ : ℕ[X]} {D₀ ε : ℝ}

structure Routine (d m p : ℕ) where
  call : ∀ (W B : Wire), Memory m p → Next m p W B →
    Code (Both W (Station.Input d m p)) B

def Certified (c : Routine d m p) (D ε : ℝ) (P : ℕ[X]) :=
  0 < D ∧ ∀ (W B : Wire) (Y : Memory m p) (k : Next m p W B),
    Serves Y D ε P k (c.call W B Y k)

theorem routines (hs : Speed ε) :
    ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ (d m p : ℕ), l*width m^2 ≤ d → p ≤ 4*width m →
      ∃ c : Routine d m p, Certified c D ε P := by
  obtain ⟨l,D,P,hD,hc⟩ := hs
  refine ⟨l,D,P,hD,?_⟩
  intro d m p hd hp
  choose a ha using hc d m p hd hp
  exact ⟨⟨a⟩,hD,ha⟩

abbrev Label (m p : ℕ) := Memory m p × Route m

def run (c : Routine d m p) (Y : Memory m p) :
    Flow (Station.Input d m p) (fun _ : Label m p => Answer m p) :=
  fun W B _ k => c.call W B Y (fun V F => k (V,F))

def Posted (g : Gauge K) (h t : ℕ) (D ε : ℝ) (Y : Memory m p)
    (B : Mid m K) (R : EntryTable m p K) (l : Label m p)
    (u : Answer m p K) (r : ℝ) :=
  Answered g h t Y l.1 B R u.1.1 u.1.2 ⟨l.2,u.2⟩ ∧ r = 1+Station.charge D ε Y l.1

variable [DecidableEq K] {c₀ : Routine d m p}

theorem Certified.pays (hc : Certified c₀ D₀ ε P₀)
    (hz : Stage.Alphabet g h z) (hb : Small g h B) (hr : Small g h R)
    (ho : Held g h Y B R x u₀) :
    Pays g (run c₀ Y) (z,B,R,x,u₀)
      (Posted g h (P₀.eval (h+d+m)) D₀ ε Y B R) (P₀.eval (h+d+m)) := by
  intro W V no k e Q r b hn
  let next := fun (Z : Memory m p) (f : Route m) => k (Z,f)
  have go (Z : Memory m p) (y : Fin m → K) (v : Probe p K) (F : Flat m K)
      (hf : Answered g h (P₀.eval (h+d+m)) Y Z B R y v F) :
      0 ≤ r ∧ ∃ l : ℕ, (l:ℝ)+Station.charge D₀ ε Y Z ≤ (⌊r⌋₊:ℝ) ∧
        Runs g (next Z F.toRoute) (e,(y,v),F.wt) Q l b := by
    obtain ⟨i,hi,hg⟩ := hn (Z,F.toRoute) ((y,v),F.wt)
      (1+Station.charge D₀ ε Y Z) ⟨hf,rfl⟩
    have hs : 0 ≤ Station.charge D₀ ε Y Z := by
      have := hc.1
      unfold Station.charge
      positivity
    refine ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i],i,?_,hg⟩
    linarith [Nat.lt_floor_add_one r]
  have hs := hc.2 W V Y next K g h z B R x u₀ e
  have hr₀ : 0 ≤ r := by
    by_contra hl
    obtain ⟨_,_,hu⟩ := hs (fun _ => False) 0 0 hz hb hr ho
      (fun Z y v F hf => (hl (go Z y v F hf).1).elim)
    exact hu
  exact ⟨_,Nat.floor_le hr₀,hs Q _ _ hz hb hr ho (fun Z y v F hf => (go Z y v F hf).2)⟩
end Square
end Rank2.Local
