import FastLDMI.Global.Join.Travel
import FastLDMI.Numeric.Dynamic.Setup

/-! # Capacities, list layout and integral scales for all dimensions -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

def rows (i : ℕ) := 2*i+2
def size (i : ℕ) := 64*(4*i+1)
def largeLimit (N : ℕ) := 1000000 * bits N

theorem limit_adequate (N : ℕ) : 2048*(quota N+1) ≤ largeLimit N := by
  have := bits_pos N
  unfold quota largeLimit
  omega

theorem limit_log (N : ℕ) : 6+N.log2 ≤ largeLimit N := by
  unfold largeLimit bits
  omega

abbrev Term (m i : ℕ) := Fin (width m i)
abbrev Point (m i : ℕ) := Axes (Term m i) (Fin i)
abbrev Label (m i : ℕ) := Data (Term m i) (Fin i)

def both (m i : ℕ) : Axis (Point m i) :=
  .sum (ordinal (width m i)) (.sum (ordinal i) (ordinal i))

def parameters (N D : ℕ) := Margin.parameters N D 300 N

theorem chosen {N D : ℕ} (p : 0 < N) (d : 0 < D) :
    Margin.Chosen N D 300 (parameters N D) :=
  (Margin.setup_run p d (by decide : 2 ≤ 300)).1

def label (m i M : ℕ) (a : 0 < M) : Label m i :=
  ⟨(ordinal i).indices,(ordinal (width m i)).indices,(ordinal i).contains,
    i,(ordinal_len i).le,4,by decide,M,a⟩

theorem lists (m i M : ℕ) (a : 0 < M) : FastLDMI.Layout (label m i M a) :=
  ⟨(ordinal _).nodup,(ordinal _).nodup,(ordinal _).contains⟩

structure Geometry (m i N u : ℕ) (data : Label m i) : Prop where
  size : Service.Size (both m i).len N data.M u
  labels : i+i ≤ width m i
  room : 2*i+2 ≤ m
  terms : width m i ≤ N
  pairs : i ≤ N
  capacity : m ≤ 2*N
  four : data.charge = 4
  ceiling : data.ceiling = i
  storage : FastLDMI.Layout data
  log : 6+N.log2 ≤ largeLimit N

theorem positive (i : ℕ) : 0 < size i := by unfold size; omega

theorem shape (i : ℕ) {s : Margin.Settings} (c : Margin.Chosen (size i) D 300 s) :
    Geometry (rows i) i (size i) s.2.1 (label (rows i) i s.1 c.bound.mpos) := by
  have w : (both (rows i) i).len = width (rows i) i + (i+i) := by
    rw [Axis.length_eq]
    simp only [Point,Axes,Term,Fintype.card_fin,Fintype.card_sum]
  have big : 4 ≤ s.1 := by
    have z := c.bound.cover
    by_contra! b
    have h := Nat.pow_le_pow_left (show s.1 ≤ 3 by omega) 2
    unfold size at z
    omega
  have lim : s.2.1 ≤ s.1 := by
    have z := c.bound.small
    by_contra! b
    have h := Nat.pow_le_pow_left b.le 2
    nlinarith
  have high : 3 ≤ s.1 := by omega
  refine ⟨⟨?_,?_,c.bound.cover,c.size,c.bound.quarter,lim,high,c.bound.upos⟩,
    ?_,le_rfl,?_,?_,?_,rfl,rfl,lists ..,limit_log _⟩
  all_goals unfold width rows size at *; omega

theorem geometry {D : ℕ} (i : ℕ) (d : 0 < D) :
    Geometry (rows i) i (size i) (parameters (size i) D).2.1
      (label (rows i) i (parameters (size i) D).1
        (chosen (positive i) d).bound.mpos) :=
  shape i (chosen (positive i) d)

namespace Geometry
variable {data : Label m i} {u : ℕ} (f : Geometry m i N u data)
include f

theorem pos : 0 < N := by have := f.size.large; omega
theorem width_pos : 0 < width m i := by unfold width; have := f.room; omega
theorem vertex_pos : 0 < m := by have := f.room; omega
theorem room_axis : Fintype.card (Point m i) + 2 ≤ N := by
  have a := f.size.large
  have p := f.size.pos
  rw [← (both m i).length_eq]
  omega

end Geometry

end
end FastLDMI.Global
