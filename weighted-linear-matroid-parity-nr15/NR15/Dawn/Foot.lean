import NR15.Dawn.Advance

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


inductive Foot (q : Fin n → Y) (f : Mem Bool) :
    Cabinet F → Cabinet F → Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F →
    List (Cabinet F) → Prop where
  | stop {U H : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H} {P : H → FamilyOut F (Fin n)} {z : Cabinet F} {D : Matrix (Fin n) (Fin n) F} (s : Dune.Placed q f z A P) (e : leftTime z = 0) : Foot q f z z D D []
  | step {U H : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H} {P : H → FamilyOut F (Fin n)} {z z' : Cabinet F} {D G : Matrix (Fin n) (Fin n) F} {l : List (Cabinet F)} (w : Look A z P) (s : Dune.Placed q f z A P)
      (tail : Foot q f (hopBack z) z' (TickMatrix w * D) G l) : Foot q f z z' D G (z::l)

section
open Classical
variable {P₀ : H → FamilyOut F (Fin n)} {d π : Fin n → ℤ} {u α : ℤ}
  {J : Matrix (Fin n) (Fin n) F} {color : Fin n → Bool}
  {W : (Fin n → F) →ₗ[F] (Fin n → F)}
set_option maxHeartbeats 900000 in
theorem travelled (j : Walk A z P₀ z') (p₀ : Dune.Placed q f z A P₀) (r : Frame d π α K x A z u D)
    (h : Separated d π K) (m : Timed d π α x)
    (a : Uncut J root (piles n z) (Wedge.home A) B.B (transport D K) M)
    (e : Pulls D M W) (b : Preserves D color (shade n z)) (g : Internal q D)
    (c : Partitioned q A) (k : Rect z v (transport D C)) (l : leftTime z ≤ T) :
    ∃ G N path, Passage d π α K x (u+leftTime z) (evalAt n z'.1.1.1.2) G ∧
      Above (evalAt n z'.1.1.1.2) (G *ᵥ x) (α+(u+leftTime z)) ∧
      Pulls G N W ∧ Preserves G color (shade n z') ∧ Internal q G ∧
      Reached J root z' (transport G K) (G *ᵥ x) N ∧
      Rect z' (action^[T] (z,v)).2 (transport G C) ∧ Tracks z z' D G ∧ Foot q f z z' D G path := by
  induction j generalizing u D M T v with
  | stop y i =>
    rw [i,Nat.cast_zero,add_zero,idle (_,v) i]
    exact ⟨D,M,[],r.route,r.above y,e,b,g,⟨_,_,inferInstance,inferInstance,_,_,_,y,r.source,a⟩,k,
      (fun _ _ _ => id),.stop p₀ i⟩
  | @step U H _ B A z y P₀ w _ ih =>
    letI : Fintype H := Fintype.ofInjective A.hub (Function.LeftInverse.injective A.own)
    have t := w.le
    have p := w.pos
    cases T with
    | zero => omega
    | succ T =>
      obtain ⟨L,a',e'⟩ := event w a
      have k' := step_rect w k
      rw [transport_comp] at a' k'
      have eq : u+(elapsed z:ℤ)+leftTime (hopBack z) = u+leftTime z := by
        rw [Look.spent];omega
      obtain ⟨G,N,path,y₀,y₁,y₂,y₃,y₄,y₅,y₆,y₇,tail⟩ := ih (p₀.next w) (r.step h m w) a' (e'.comp e)
        (tick_side w b) ((c.tick w).comp g) (c.step w) k' (by rw [Look.spent];omega : leftTime _ ≤ T)
      rw [← eq,Function.iterate_succ_apply,one w]
      refine ⟨G,N,z::path,y₀,y₁,y₂,y₃,y₄,y₅,y₆,?_,.step w p₀ tail⟩
      intro i r v z₀
      apply y₇ i r v
      rw [tick_trial w i r,z₀,mulVec_mulVec]

end

end NR15.Dawn
