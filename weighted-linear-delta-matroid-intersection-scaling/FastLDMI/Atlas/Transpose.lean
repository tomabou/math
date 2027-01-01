import FastLDMI.Atlas.Paint

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Atlas
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N G H Z X Y : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
open Pulse Rise Crest
variable {R β c : ℕ} {v : Axis V} {T : MM.Seed} {r : List (Event V K)}
   {F : V → V → Pulse K} {U : Type} [Fintype U] [DecidableEq U] {e : U → V}
   {x₀ y₀ : Matrix V V K × Matrix V V K}
   {l₀ : List (Current.Entry V K)} {fast : Bool} {J : Finset V}
variable [DecidableEq K]

variable {p₀ : Engine V K}


open Small.Code
theorem same_mul (l : External.Same C A B) (s : Borderless (inside C) H) :
    External.Same C (A*H) (B*H) := by
  intro i j g
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  by_cases h : H k j = 0
  · simp [h]
  rw [l _ _ ((s h).mpr g)]

theorem exact_column (s : Stays C H) (h : External.Acts C A H B) :
    External.Same C B (A*H) := by
  intro i j t
  have d := h (Span.subtype (inside C))
  rw [← External.multiply_in s.1 (Span.subtype _)] at d
  exact congrFun (congrFun d i) ⟨j,t⟩

def channel (v : Axis V) (C : Finset V) (p : Matrix V V K → Pulse (Matrix V V K)) :
    Engine V K :=
  fun o => do
    let A ← slab v v C univ (fun i j => o j i)
    let B ← p A
    External.display v v C B

theorem turn_budget (v : Axis V) (C : Finset V) (d : v.len ≤ M^2)
    (u : 1 ≤ M) (l : C.Nonempty) (g : ∀ i ∈ C, ∀ j, (F i j).time ≤ 200) :
    (slab v v C univ F).time ≤ 1500*M^2*C.card := by
  apply External.slab_budget (n:=M^2) _ _ _ _ (by omega) _ (card_pos.mpr l)
      (pow_pos u _) (by intros; apply g; assumption)
  rw [card_univ,← v.length_eq,mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem channel_ok {p : Matrix V V K → Pulse (Matrix V V K)}
    (s : Stays C H) (d : v.len ≤ M^2) (u : 1 ≤ M) (l : C.Nonempty)
    (t : ∀ A, (p A).Ensures (fun B => Bᵀ = Aᵀ*H) k) :
    Sends C H (k+2+3000*M^2*C.card) (channel v C p) := by
  refine ⟨s,?_⟩
  intro A o r
  let X := slab v v C univ (fun i j => o j i)
  have h : External.Same C X.valᵀ A := by
    intro i j h
    rw [transpose_apply,slab_val,if_pos ⟨h,mem_univ _⟩]
    exact (r i j h).1
  have w := turn_budget v C d u l (F:=fun i j => o j i) (fun _ g _ => (r _ _ g).2)
  unfold channel
  refine (after_time w ((t X.val).then_do (m:=1500*M^2*C.card) ?_)).mono (by linarith)
  intro B b
  refine ⟨?_,?_⟩
  · intro i j g
    rw [External.display_val v v C B i j g,b]
    exact same_mul h s.1 _ _ g
  unfold External.display
  apply External.slab_budget (n:=M^2) _ _ _ _ (by omega) _ (card_pos.mpr l)
    (pow_pos u _) (by intros; rw [cell_time];decide)
  rw [card_univ,← v.length_eq]
  exact Nat.mul_le_mul_right _ (by omega)


end
end FastLDMI.Atlas
