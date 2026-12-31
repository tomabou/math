import Rank2.Meso.Panel

/-! Use the common rectangular kernels for any requested width, including a zero-width strip. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {I J T U V : Type} [Fintype I] [Fintype J] [Fintype T] [Fintype U] [Fintype V]
    {W : Wire} {z : W K} {r : U → I} {l : V → J}
    {i j v₀ t₀ w' N : ℕ}

def reach (m : ℕ) := 8*width m
def edge (m H : ℕ) := H+reach m+1
def striped (m H : ℕ) := panelH (reach m) (edge m H)

theorem unitSteps (d s : ℕ) : 0 < steps d s := Nat.succ_pos _

theorem cover (hd : 0 < d) (s : ℕ) : s ≤ steps d s * d :=
  (Thin.split_bound d s hd).trans_eq (Nat.mul_comm ..)

theorem expand (h : Envelope i j (8*d) w H) (hs : s ≤ reach m) :
    Stripe.Full i j (steps d s * (8*d)) (77*steps d s*w) (edge m H) ∧
    Budget i j (steps d s * (8*d)) (steps d s*w) := by
  have ht : H+steps d s ≤ edge m H := by
    unfold steps edge
    have := Nat.div_le_self s d
    omega
  exact ⟨(h.toFull.replicate h.toBudget (unitSteps d s)).weaken (by ring_nf;omega) ht,
    h.toBudget.inflate (unitSteps d s)⟩

theorem covers (hd : 0 < d) (hs : i ≤ 8*s) : i ≤ steps d s * (8*d) := by
  rw [Nat.mul_left_comm]
  exact hs.trans (Nat.mul_le_mul_left _ (cover hd _))

theorem price_eq (d s w : ℕ) :
    panelW (77*steps d s*w) (steps d s*w) = getW 129 d w s := by
  unfold panelW getW
  ring

theorem Room.controls (hr : Room m n p b d w H) (ha : a ≤ b) :
    Fintype.card (Line a) ≤ 8*b ∧ 8*b ≤ reach m := by
  rw [line_size]
  unfold reach
  have := hr.narrow
  omega

theorem Room.columns (hr : Room m n p b d w H) (ha : a ≤ b) (hs : s ≤ reach m)
    (hi : Fintype.card I ≤ reach m) (hv : Fintype.card V ≤ reach m)
    (hl : Fintype.card V ≤ 8*s)
    (o : View W I J (Line a)) (l : V → J) :
    ∃ p, Panel o id l p (getW 129 d w s) (striped m H) := by
  obtain ⟨hf,hb⟩ := expand hr.mul hs
  obtain ⟨ht,hm⟩ := hr.controls ha
  rw [←price_eq]
  exact panel o id l (rate hf.mdb hb.roll.swap hi (covers hr.pos hl) ht hi hv (ht.trans hm))

theorem Room.rows (hr : Room m n p b d w H) (ha : a ≤ b) (hs : s ≤ reach m)
    (hj : Fintype.card J ≤ reach m) (hu : Fintype.card U ≤ reach m)
    (hr' : Fintype.card U ≤ 8*s)
    (o : View W I J (Line a)) (r : U → I) :
    ∃ p, Panel o r id p (getW 129 d w s) (striped m H) := by
  obtain ⟨hf,hb⟩ := expand hr.mul hs
  obtain ⟨ht,hm⟩ := hr.controls ha
  rw [←price_eq]
  exact panel o r id (rate hf.dmb hb.roll (covers hr.pos hr') hj ht hu hj (ht.trans hm))

theorem full (he : Envelope (8*width m) (8*width m) (8*b) w H)
    (hb : 0 < b) (hn : b ≤ width m) (hs : s ≤ m) (ha : a ≤ b+s)
    (hi : Fintype.card I ≤ reach m) (hj : Fintype.card J ≤ reach m)
    (o : View W I J (Line a)) :
    ∃ p, Panel o id id p (getW 129 b w s) (striped m H) := by
  have h₀ : s ≤ reach m := by unfold reach width;omega
  obtain ⟨hf,hb'⟩ := expand he h₀
  have h₁ : Fintype.card (Line a) ≤ reach m := by rw [line_size];unfold reach width at *;omega
  have h₂ : Fintype.card (Line a) ≤ steps b s * (8*b) := by
    have := cover hb s
    have := Nat.le_mul_of_pos_left b (unitSteps b s)
    rw [line_size,Nat.mul_left_comm]
    omega
  rw [←price_eq]
  exact panel o id id (rate hf.mbd hb' hi hj h₂ hi hj h₁)

end Delay
end Rank2.Meso
