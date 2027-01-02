import NR15.Chain.Run

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
variable {x : Task F} {y y₁ y₂ : Answer F} {s : Call F} {W : ℕ → Fin n → F}

variable {j u d₁ d₂ t₁ t₂ k₁ k₂ : ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}


open Mouth

theorem mass_sdiff (p : Scale) (v₀ : E ⊆ S) : Mouth.mass p (S \ E) + Mouth.mass p E = Mouth.mass p S := by
  generalize hU : S \ E = U
  have dis : Disjoint U.toFinset E.toFinset :=
    Finset.disjoint_left.mpr (by
      intro i v w
      have v₀ := Set.mem_toFinset.mp v
      rw [← hU] at v₀
      exact v₀.2 (Set.mem_toFinset.mp w))
  unfold Mouth.mass
  have e : U.toFinset ∪ E.toFinset = S.toFinset := by
    ext i
    simp only [Finset.mem_union,Set.mem_toFinset]
    rw [← hU,Set.mem_sdiff]
    exact ⟨fun h => h.elim And.left (fun t => v₀ t),fun h => or_iff_not_imp_right.mpr fun k => ⟨h,k⟩⟩
  exact (Finset.sum_union (f:=fun i : Fin n => Mouth.value p i.val) dis).symm.trans (congrArg (fun s => ∑ i ∈ s, Mouth.value p (i : Fin n).val) e)

def count (p : Scale) (h : ℕ) (κ : Spin.Archive F (Fin n)) (X₀ : List (Fin n))
    (z z' : Cabinet F) (c : Deck F n) (σ : Fin n → ℤ) (L L₃ : List (Stroke F n))
    (J N t : ℕ) (S E : Set (Fin n)) :=
  2*(N*t) + Volume.cost p h κ X₀ (deck n z) (deck n z') c σ L L₃ J +
    (Mouth.mass p S - Mouth.mass p E)

theorem pairs (p : Scale) (x : E ⊆ S₁) (y : S₁ ⊆ E₂) (z : E₂ ⊆ S)
    (a : k₁+k₂ = k) :
    2*(N*t₁)+k₁+(Mouth.mass p S₁-Mouth.mass p E) + (2*(N*t₂)+k₂+(Mouth.mass p S-Mouth.mass p E₂)) ≤
      2*(N*(t₁+t₂))+k+(Mouth.mass p S-Mouth.mass p E) := by
  have u := Mouth.monotone (p:=p) x
  have v := Mouth.monotone (p:=p) y
  have w := Mouth.monotone (p:=p) z
  rw [Nat.mul_add]
  omega

theorem top (p : Scale) (x : E ⊆ S₁) (y : S₁ ⊆ S)
    (a : k₁+k₂ = k) (u₀ : 1 ≤ t₁) (u₁ : d ≤ t₂) :
    N*(t₁+1)+k₁+Mouth.mass p (S \ S₁)+N*d ≤ 2*(N*(t₁+t₂))+k+(Mouth.mass p S-Mouth.mass p E) := by
  have u := Mouth.monotone (p:=p) x
  have v := mass_sdiff p y
  have w := Nat.mul_le_mul_left N u₁
  have r := Nat.le_mul_of_pos_right N u₀
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add]
  omega

theorem half_size (e : k ≤ 2^(u+1)) (x : k/2=d) (y : k=d+l) :
    l ≤ 2^u ∧ d ≤ 2^u := by rw [pow_succ] at e; omega

theorem bid_pair {u v q : ℕ} (r : 0 ≤ δ) (s : 0 < H)
    (a : u+v ≤ q) (b : c₀ ≤ bid δ N H q)
    (x : c₁ ≤ (k₁:ℝ) + j*bid δ N H u)
    (y : c₂ ≤ (k₂:ℝ) + j*bid δ N H v) :
    c₀+(c₁+c₂) ≤ ((k₁+k₂:ℕ):ℝ) + ((j+1:ℕ):ℝ)*bid δ N H q := by
  have e := mul_le_mul_of_nonneg_left (bid_mono (N:=N) r s a) (Nat.cast_nonneg (α:=ℝ) j)
  rw [bid,Nat.cast_add,mul_add] at e
  unfold bid at *
  push_cast
  linarith only [e,b,x,y]

end NR15.Chain
