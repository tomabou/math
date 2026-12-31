import Rank2.Forest.RebuildDense
import Rank2.OnlineLocal.Sum

/-! Evaluating both probes from the terminal table.
The bound in this file is used at every dense boundary and is
independent of the number of earlier probe changes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Rebuild
open Run Circuit Internal Code

variable {m p d h c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {a : Fin m → K} {z : Fin d → K} {g : Gauge K}

abbrev Input (d m p : ℕ) := Both (Point d) (Both (Point m)
  (Both (Mat (Line m) (Line m)) (Both (Mat (Line m) (Fin p))
    (Both (Mat (Fin p) Unit) (Mat (Fin p) Unit)))))

abbrev Images (m : ℕ) := Both (Mat (Line m) Unit) (Mat (Line m) Unit)

abbrev Context (d m p : ℕ) := Both (Input d m p) (Images m)

def rawR (d m p : ℕ) : Code (Input d m p) (Mat (Line m) (Fin p)) :=
  .seq .snd (.seq .snd (.seq .snd .fst))

def rawC (d m p : ℕ) : Code (Input d m p) (Mat (Line m) (Line m)) :=
  .seq .snd (.seq .snd .fst)

def probeV (d m p : ℕ) : Code (Input d m p) (Mat (Fin p) Unit) :=
  .seq .snd (.seq .snd (.seq .snd (.seq .snd .fst)))

def probeU (d m p : ℕ) : Code (Input d m p) (Mat (Fin p) Unit) :=
  .seq .snd (.seq .snd (.seq .snd (.seq .snd .snd)))

def measured {A : Wire} (f : Bank A (Line m) (Fin p))
    (r : Bank A (Fin p) Unit) : Bank A (Line m) Unit :=
  fun i j => .fixedSum fun k => .mul (f i k) (r k j)

theorem delivered {A : Wire} {x : A K} {f : Bank A (Line m) (Fin p)}
    {r : Bank A (Fin p) Unit} (hf : Delivers g f x R 4 h)
    (hr : Delivers g r x v 4 h) :
    Delivers g (measured f r) x (R*v)
      (Fintype.card (Fin p)*10+1) (Fintype.card (Fin p)*(h+h+2+3)+2) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Gives.fixedSum fun k => (hf i k).mul (hr k j)

def prepare (d m p : ℕ) : Code (Input d m p) (Images m) :=
  .pair (.matrix (measured (Code.get (rawR d m p)) (Code.get (probeV d m p))))
    (.matrix (measured (Code.get (rawR d m p)) (Code.get (probeU d m p))))

def input (z : Fin d → K) (a : Fin m → K) (C : Mid m K) (R : EntryTable m p K)
    (v u : Probe p K) : Input d m p K := (z,a,C,R,v,u)

def context (z : Fin d → K) (a : Fin m → K) (C : Mid m K) (R : EntryTable m p K)
    (v u : Probe p K) : Context d m p K := (input z a C R v u,R*v,R*u)

def prepareW (m p : ℕ) := 2*matCost (m*2) 1 (p*10+1)
def prepareH (p h : ℕ) := h + (p*(h+h+2+3)+2)

theorem image (hr : Small g h R) (hv : Small g h v) :
    Small g (prepareH p h) (R*v) := by
  have h₁ : Delivers g (Code.get (.snd : Code (Both (Mat (Fin p) Unit)
      (Mat (Line m) (Fin p))) _)) (v,R) R 4 h := Delivers.saved hr _
  have h₂ : Delivers g (Code.get (.fst : Code (Both (Mat (Fin p) Unit)
      (Mat (Line m) (Fin p))) _)) (v,R) v 4 h :=
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hv
  exact (h₁.mul h₂).small.mono (by rw [Fintype.card_fin,prepareH];omega)

theorem prepared (hr : Small g h R) (hv : Small g h v) (hu : Small g h u) :
    Meets ((prepare d m p).run (height g) (input z a C R v u))
      (R*v,R*u) (prepareW m p) (prepareH p h) := by
  have hr' : Delivers g (Code.get (rawR d m p)) (input z a C R v u) R 4 h :=
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hr
  have hv' : Delivers g (Code.get (probeV d m p)) (input z a C R v u) v 4 h :=
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hv
  have hu' : Delivers g (Code.get (probeU d m p)) (input z a C R v u) u 4 h :=
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hu
  have hh := pair_meets (delivered hr' hv').pack (delivered hr' hu').pack
  simp only [Fintype.card_fin,Fintype.card_unit,Fintype.card_prod,Line,max_self] at hh
  exact hh.weaken (by rw [prepareW,two_mul]) (Nat.le_add_left ..)

def dense (d m p : ℕ) : Task (Context d m p) d m p where
  alphabet := .seq .fst .fst
  probe := .seq .fst (probeV d m p)
  live := .seq .snd .fst
  depot := direct (.seq .fst (.seq .snd .fst)) (reader
    (Code.get (.seq .fst (rawC d m p))) (Code.get (.seq .fst (rawR d m p)))
    (Code.get (.seq .snd .fst)) (Code.get (.seq .snd .snd)))

theorem dense_open (hp : p ≤ 4*width m) (hh : (m+1)*(2*c+7) ≤ h)
    (hz : Stage.Alphabet g c z) (ha : Stage.Bounded g h a)
    (hc : Small g h C) (hr : Small g h R) (hv : Small g h v) (hu : Small g h u) :
    Open (dense d m p) g (context z a C R v u) c 4 (prepareH p h) (price m p) z a C R v u := by
  have hs : h ≤ prepareH p h := Nat.le_add_right ..
  have ht : 2 ≤ prepareH p h := by unfold prepareH;omega
  refine ⟨hz,⟨rfl,le_rfl,le_rfl⟩,⟨rfl,le_rfl,le_rfl⟩,⟨rfl,le_rfl,le_rfl⟩,?_,
    hp,le_rfl,ht,hh.trans hs,hr.mono hs,fun _ hy => image hr (hy.mono hh)⟩
  refine direct_ok ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,ha.mono hs⟩
    (supplies ?_ ?_ ?_ ?_ ht)
  · exact Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (hc.mono hs)
  · exact Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (hr.mono hs)
  · exact Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (image hr hv)
  · exact Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (image hr hu)

end Rank2.Forest.Rebuild
