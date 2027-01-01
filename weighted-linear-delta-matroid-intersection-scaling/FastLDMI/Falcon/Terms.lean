import FastLDMI.Falcon.Produce

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Falcon
open Global.Finder Arms Polar Reef Crag Ibis Egret
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}
    {ρ : U → ℤ} {m : Heavy.Machine U K} {γ n c N : ℕ} {w₀ : Axis U}
    {T : Folio U V K} {Y : List (Stub U V)}
open Pulse
variable {C : Context U V K} {X : Site V K}
    {β b₀ n₀ : ℕ} {D : Axis V} {j₀ : Carries C X L T c N b₀ n₀}
    {unpack : Finset V → Pulse (Finset U)}
variable {r₀ : Ready w₀ D C T S h L unpack pick β c N b₀}
    {t₀ : Labels k L.entries (k::A) tag} {align : (special L.entries).map tag = A}


def budget (n : ℕ) := 1000*(Dale.fee n+1)
def rate (n : ℕ) := fee (budget n)

include g₀ j₀ w in
theorem rod_limit (w₀ : Axis U) (v : f p ≠ 0) : L.rods.length ≤ Heavy.side S h := by
  obtain ⟨tag,b,_,_⟩ := numbered (w:=w) (g₀:=g₀)
    (missing_ok j₀.matching w₀ k) j₀.matching
  exact Ibis.size (τ:=b) (g₀:=g₀) w v

include g₀ j₀ w r₀ in
theorem prepared (v : f p ≠ 0) (x : Pulse (Folio U V K)) (t : x.val = T)
    (r : x.time ≤ c*(b₀+L.rods.length)*N) (z : c*(b₀+Heavy.side S h) ≤ β*Heavy.side S h) :
    (x >>= fun T => produce w₀ D k p S f h q a C T unpack).Ensures
      (Solution k S B f h q a (fee β)) (2210*β*w₀.len*Heavy.side S h) := by
  have y := produce_ok (w:=w) (g₀:=g₀) (j₀:=j₀) (r₀:=r₀) v
  have n := rod_limit (w:=w) (g₀:=g₀) (j₀:=j₀) w₀ v
  have a := Nat.mul_le_mul ((Nat.mul_le_mul_left c (Nat.add_le_add_left n b₀)).trans z)
    r₀.room.rank
  have b := Nat.mul_le_mul (Budget.pos (v:=r₀.room)) (r₀.room.side.trans r₀.room.cover)
  exact (Pulse.fixed t r y).mono (by ring_nf at a b ⊢;omega)

include w
theorem bounds (w₀ : Axis U) : 1 ≤ Heavy.side S h ∧ Heavy.side S h ≤ w₀.len := by
  refine ⟨Crane.positive_side S h,?_⟩
  rw [w₀.length_eq]
  have := Crane.exists_two (w:=w)
  have := Crane.total S h
  omega

theorem time_bound (w₀ : Axis U) (n : ℕ) : 1 ≤ w₀.len * Heavy.side S h ∧
    w₀.len * Heavy.side S h ≤ budget n * w₀.len * Heavy.side S h := by
  obtain ⟨s,h⟩ := bounds (w:=w) w₀
  exact ⟨Nat.mul_le_mul (s.trans h) s, Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left w₀.len (by unfold budget;omega))⟩

end
end FastLDMI.Falcon
