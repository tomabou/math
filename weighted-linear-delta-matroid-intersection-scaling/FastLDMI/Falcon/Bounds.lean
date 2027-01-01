import FastLDMI.Falcon.Panel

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


namespace Budget
variable {W d₁ s m r : ℕ} {v : Budget W d₁ s β c N b₀}
include v

theorem scaled : s ≤ β*s := Nat.le_mul_of_pos_left _ v.fee

theorem pos : 1 ≤ β*s := v.side.trans (scaled (v:=v))

theorem limit (a : m ≤ c*b₀) :
    m+1 ≤ Falcon.fee β*s ∧ 44+(10+62*(m+1)+c*b₀)+m*41 ≤ Falcon.fee β*s := by
  have y := v.amount
  unfold Falcon.fee;rw [Nat.mul_assoc];omega

theorem lookup :
    8+c*b₀*N+100*W*s ≤ Falcon.fee β*W*s := by
  have a := Nat.mul_le_mul (Nat.le_of_succ_le v.amount) v.rank
  have b := Nat.mul_le_mul_left W (scaled (v:=v))
  have d := Nat.mul_le_mul_left W (pos (v:=v))
  have := v.side.trans v.cover
  unfold Falcon.fee;ring_nf at a b d ⊢;omega

theorem setup (a : m ≤ c*b₀) (e : m+1 ≤ W) (g : r ≤ s) :
    6+(4+d₁*5+1)+(1+1)+
    (13+W*7+(m+1)*(27+W*11+(10+62*(m+1)+c*b₀)+m*57)+1)+
    (11+W*5+W*26+1)+(200*(r+1)^2+1)+(12+W*5+W*55+1)+5 ≤ 2000*β*W*s := by
  have b := v.amount
  have y := v.cover
  have u := v.side
  have z := v.axes.trans v.rank
  have m' : m+1 ≤ β*s := by omega
  have x : m+1 ≤ W := e
  have h₁ := Nat.mul_le_mul m' e
  have h₂ := Nat.mul_le_mul_right W m'
  have h₃ := Nat.mul_le_mul e (Nat.le_of_succ_le b)
  have h₄ := Nat.mul_le_mul_left W (pos (v:=v))
  have h₅ := Nat.mul_le_mul (g.trans y) (g.trans (scaled (v:=v)))
  ring_nf at h₁ h₂ h₃ h₄ h₅ ⊢
  omega

theorem init (g : m ≤ W) :
    2+(12+W*38+m*31+1)+(3+m*33+1)+2000*β*W*s ≤ 2200*β*W*s := by
  have t := Nat.mul_le_mul_left W (pos (v:=v))
  have := v.side.trans v.cover
  ring_nf at t ⊢;omega
end Budget

end
end FastLDMI.Falcon
