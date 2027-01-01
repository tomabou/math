import FastLDMI.Numeric.Dynamic.Rules

/-!
# Concrete band parameters

The medium range begins above a product of a fourth root with the
margin factors. The constants ensure that even the last look-ahead
fits inside a square-root height. These statements hold for every
positive input size, without an eventual lower threshold.
-/

namespace FastLDMI.Numeric.Dynamic.Margin

open Dispatch Scaling

def stretch (R ρ : ℕ) := 8 * (R * ρ)
def threshold (R ρ u : ℕ) := 256 * stretch R ρ * u
def slack (R ρ : ℕ) := 1024 * stretch R ρ

structure Config (n M u R D ρ : ℕ) : Prop where
  pos : 0 < n
  cover : n ≤ M^2
  ratio : 2 ≤ R
  degree : 0 < D
  large : M ≤ u^2
  small : u^2 ≤ 4*M
  enough : n ≤ ρ^D

variable {n M u R D ρ T L s i p q : ℕ}

theorem Config.make (pos : 0 < n) (cover : n ≤ M^2) (ratio : 2 ≤ R)
    (degree : 0 < D) (enough : n ≤ ρ^D) : Config n M (root M) R D ρ := by
  have m : 0 < M := by by_contra! h; simp [show M = 0 by omega] at cover; omega
  exact ⟨pos,cover,ratio,degree,(Nat.lt_succ_sqrt' _).le,root_sq m,enough⟩

namespace Config

variable (c : Config n M u R D ρ)
include c

theorem mpos : 0 < M := by
  by_contra! h
  have e := c.pos.trans_le c.cover
  simp [show M = 0 by omega] at e

theorem rpos : 0 < ρ := by
  by_contra! h
  have e := c.pos.trans_le c.enough
  simp [show ρ = 0 by omega,zero_pow c.degree.ne'] at e

theorem upos : 0 < u := by
  by_contra! h
  have e := c.mpos.trans_le c.large
  simp [show u = 0 by omega] at e

theorem spos : 0 < stretch R ρ :=
  Nat.mul_pos (by decide) (Nat.mul_pos ((show 0 < 2 by decide).trans_le c.ratio) c.rpos)

theorem quarter : n ≤ u^4 := by
  rw [show 4 = 2*2 by rfl,pow_mul]
  exact c.cover.trans (Nat.pow_le_pow_left c.large _)

theorem rate : Rate M (threshold R ρ u) u (slack R ρ) := by
  refine ⟨Nat.mul_pos (by decide) c.spos,?_⟩
  calc
    _ = 256*stretch R ρ*u^2 := by unfold threshold; ring
    _ ≤ 256*stretch R ρ*(4*M) := Nat.mul_le_mul_left _ c.small
    _ = _ := by unfold slack; ring

theorem fit (lo : threshold R ρ u ≤ T) (hi : T ≤ 128*M) :
    stretch R ρ * Zone.span n T ≤ M := by
  let s := stretch R ρ
  have a : 256*s ≤ T := (Nat.le_mul_of_pos_right _ c.upos).trans lo
  have b : 2*s ≤ M := by omega
  have h : 0 < T := by have : 0 < s := c.spos; omega
  have hsq : 2*s*M ≤ T*T := by
    have e : 2*s*u ≤ T := (Nat.mul_le_mul_right _ (show 2*s ≤ 256*s by omega)).trans lo
    calc
      _ ≤ 2*s*u^2 := Nat.mul_le_mul_left _ c.large
      _ ≤ (2*s)^2*u^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      _ = (2*s*u)^2 := (mul_pow _ _ _).symm
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul e e
  have first : 2*s*n ≤ M*(T*T) := by
    calc
      _ ≤ 2*s*M^2 := Nat.mul_le_mul_left _ c.cover
      _ = M*(2*s*M) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsq
  have second := Nat.mul_le_mul_right (T*T) b
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos h h))
  calc
    _ = 2*s*(Zone.span n T*(T*T)) := by dsimp [s]; ring
    _ ≤ 2*s*(n+T*T) := Nat.mul_le_mul_left _ (Zone.span_upper n T)
    _ = 2*s*n + 2*s*(T*T) := by ring
    _ ≤ M*(T*T) + M*(T*T) := Nat.add_le_add first second
    _ = _ := by ring

theorem zone {t : ℕ} (ht : 0 < t)
    (low : (Zone.make n M (threshold R ρ u) t).high = false)
    (medium : (Zone.make n M (threshold R ρ u) t).cap = some L) :
    stretch R ρ * L ≤ M := by
  simp only [Zone.make,Zone.high,decide_eq_false_iff_not] at low
  simp only [Zone.make,Zone.cap,if_neg low] at medium
  split at medium
  next lo =>
    have e := Option.some.inj medium
    rw [← e]
    exact c.fit lo ((Zone.floor_le ht).trans (by omega))
  next => cases medium

end Config

theorem root_margin (pos : 0 < s) (h : i ≤ s * L) : root i ≤ s * root L := by
  have e : i.sqrt ^ 2 < (s * root L)^2 := by
    calc
      _ ≤ i := Nat.sqrt_le' _
      _ ≤ s * L := h
      _ < s * (root L)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' _) pos
      _ ≤ s^2 * (root L)^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
      _ = _ := (mul_pow _ _ _).symm
  exact (Nat.pow_lt_pow_iff_left (by decide)).mp e

end FastLDMI.Numeric.Dynamic.Margin
