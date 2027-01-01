import FastLDMI.Tower.Run

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Tower
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
variable {X Y Z : List (Stash.Trace V)} {e : Stash.Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable  {G : Finset V}
variable {I : Finset V}
variable {J : Finset V} {F : V → List (Stash.Trace V)} {ρ : List (Event V K)}


omit [Fintype V] in
theorem tail_count (X : List (Stash.Trace V)) (D : Finset V) :
    silence D X.tail ≤ silence D X := by
  cases X
  · exact le_rfl
  rw [silence,List.tail_cons]
  exact Nat.le_add_left .. 

theorem single_fee {z d h g : ℕ} (b : a ≤ M^3) (w : 0 < a)
    (e : u ≤ g) (v : z ≤ 1+(d+h)) (c : M^3*(d-4) + a*u ≤ a + a*g) :
    M^3*(z-6)+a*u ≤ a*(g + share M a*h) := by
  have r : z-6 = 0 ∨ z-6+1 ≤ d-4+h := by omega
  rw [mul_add,← mul_assoc]
  have t := Nat.mul_le_mul_right h (covered M w)
  rcases r with r|r
  · rw [r,mul_zero,zero_add]
    exact (Nat.mul_le_mul_left _ e).trans (Nat.le_add_right ..)
  have s := Nat.mul_le_mul_left (M^3) r
  rw [mul_add,mul_add,mul_one] at s
  omega

omit [Fintype V] in
theorem fee (b : a ≤ M^3) (w : 0 < a) (t : Suits M a X) (D : Finset V) (Y : List (Stash.Trace V))
    (p : ℤ) :
    M^3*(heat X p-6) + a*debt D M Y ≤
      a*(debt D M (X.tail ++ Y) + share M a*silence D X) := by
  obtain ⟨U,Z,j,g,h⟩ := marked D t.tail
  obtain ⟨p',v⟩ := tail_heat X p
  rw [j] at v ⊢
  have v₀ := v.trans (Nat.add_le_add le_rfl (last_heat U Z p'))
  have u := tail_count X D
  rw [h] at u
  apply single_fee b w (d:=heat U p') (debt_append ..) (by omega)
  have c₀ := draw g w (Z++Y) p'
  rw [List.append_assoc]
  have u₀ := debt_append (D:=D) (M:=M) Z Y
  exact (Nat.add_le_add le_rfl (Nat.mul_le_mul_left a u₀)).trans c₀


end
end FastLDMI.Tower
