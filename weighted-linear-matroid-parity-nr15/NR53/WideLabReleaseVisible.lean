import NR53.InitLabPeriodSightBudget
import NR53.WideLabUpperTapeInside

/-! Upper and ordinary branches preserve the exposure witness on visible axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
variable {E : Matrix (Fin n) (Fin n) F} {mask : Mem Bool}
namespace Bound
variable {D t H R T : ℕ} {len : Mem ℕ} {J : Set (Fin n)}
  {l : ℤ} {f : Fin n → F}

namespace Sight

end Sight

/-! The final observation budget exposes every ordinary axis outside the contracted leaves. -/
section

namespace Sight

theorem extend {γ : Fin n → Bool} {H' T' : ℕ}
    (u : Sight γ H i α T) (h : H ≤ H') (y : T ≤ T') : Sight γ H' i α T' := by
  induction u generalizing T' with
  | here r k => exact .here r (k.trans h)
  | left _ u => exact .left (u y)
  | right _ u => exact .right (u y)
  | under p _ u => exact .under (p.trans y) (u (Nat.sub_le_sub_right y _))

end Sight

end

/-! The first unreachable cell contains no deferred axis, so later color changes on deferred axes cannot enlarge its visible row count. -/
section
variable {shade : Fin n → Bool}

namespace Sight

theorem cutoff_color (e : (tag x n).Known o L π p s l j f B) (u : j ∈ L)
    (v : Distance n D t x mask len) (w : Spare n D t H x mask) (b : 2 ≤ H)
    (paint : ∀ i : Fin n, mask i.val ≠ true → shade i = rowBits n x.rows i)
    (g : ∀ i ∈ L, 4*D+t < driven x i o x.count) :
    (Bands.rows shade L).card ≤ H := by
  apply le_trans _ (cutoff e u v w b g)
  apply Finset.card_le_card
  intro i h
  obtain ⟨h₀,h₁⟩ := Bands.in_rows.mp h
  have q : mask i.val ≠ true := by
    intro d
    have a₀ := v.upper i d
    rw [← driven_start] at a₀
    have y := telescope x i (Nat.zero_le o) (show o ≤ x.count from e.valid.le)
    have z := g i h₀
    omega
  exact Bands.in_rows.mpr ⟨h₀,(paint _ q).symm.trans h₁⟩

theorem BudgetAt.node_color (w : BudgetAt x (4*D+t) T (o+(d+1)) L)
    (e : (tag x n).Known (o+d) L π p s l j f B) (u : j ∈ L)
    (q : Distance n D t x mask len) (h : Spare n D t H x mask) (b : 2 ≤ H)
    (paint : ∀ i : Fin n, mask i.val ≠ true → shade i = rowBits n x.rows i) :
    ((Bands.rows shade L).card ≤ H) ∨
      (l.toNat ≤ T ∧ BudgetAt x (4*D+t) (T-l.toNat) (o+d) L) := by
  rw [← Nat.add_assoc] at w
  by_cases p : l.toNat ≤ T
  · refine .inr ⟨p,?_⟩
    intro i y
    rw [delta e y]
    have := w i y
    omega
  refine .inl (cutoff_color e u q h b paint ?_)
  intro i y
  rw [delta e y]
  have := w i y
  omega

end Sight

/-! Supply the same observable-axis witness for every coloring unchanged outside the cuts. -/
section

namespace Sight

theorem real_color (u : Spin.Taped (tag x n).Known a o α π p s P B)
    (q : Distance n D t x mask len) (h : Spare n D t H x mask) (b : 2 ≤ H)
    (paint : ∀ i : Fin n, mask i.val ≠ true → shade i = rowBits n x.rows i)
    (w : BudgetAt x (4*D+t) T (o+α.nodes) α.zone) (v : i ∈ α.zone) :
    Sight shade H i α T := by
  induction u generalizing T with
  | void => exact v.elim
  | @pair o j k π p s ne _ _ => exact .here v (pair_bound ⟨k,j,fun _ e => e⟩ b)
  | @merge o α β π p s P₀ P₁ A₀ A₁ _ r e l y =>
    obtain ⟨w₁,w₂⟩ := BudgetAt.split (d:=α.nodes) (h:=β.nodes) w e r.span
    rcases v with v|v
    · exact .left (l w₁ v)
    exact .right (y w₂ v)
  | raise _ _ j _ _ _ _ _ _ e y =>
    rcases BudgetAt.node_color w e j q h b paint with k|⟨c,m⟩
    · exact .here v k
    exact .under c (y m v)
  | adjust _ _ _ y => exact y w v

theorem upper_color (u : Upper.Taped (tag x n).Known a o X ρ π p s P B)
    (q : Distance n D t x mask len) (h : Spare n D t H x mask) (b : 2 ≤ H)
    (paint : ∀ i : Fin n, mask i.val ≠ true → shade i = rowBits n x.rows i)
    (w : BudgetAt x (4*D+t) T (o+X.nodes) X.zone) (v : i ∈ X.zone)
    (z : i ∉ X.hidden) : Sight shade H i X.full T := by
  induction u generalizing T with
  | real r => exact real_color r q h b paint w v
  | cut => exact (z v).elim
  | @merge o A Y ρ π p s P₀ P₁ A₀ A₁ _ r e l y =>
    obtain ⟨w₁,w₂⟩ := BudgetAt.split (d:=A.nodes) (h:=Y.nodes) w e r.span
    rcases v with v|v
    · exact .left (l w₁ v (fun e => z (.inl e)))
    exact .right (y w₂ v (fun e => z (.inr e)))
  | raise _ _ j _ _ _ _ _ _ e y =>
    rcases BudgetAt.node_color w e j q h b paint with k|⟨c,m⟩
    · exact .here v k
    exact .under c (y m v z)
  | adjust _ _ _ y => exact y w v z

end Sight

theorem Face.exposed_color (g : Face x root X E p P B)
    (v : Distance n D t x mask len) (w : Spare n D t H x mask) (b : 2 ≤ H)
    (paint : ∀ i : Fin n, mask i.val ≠ true → shade i = rowBits n x.rows i) :
    ∀ i ∈ X.zone, i ∉ X.hidden → Sight shade H i X.full (4*D+t) :=
  fun _ h u => Sight.upper_color g.tape.kept.taped v w b paint (fun _ _ => Nat.le_add_left _ _) h u

theorem Face.sight_color {u : ℕ} (g : Face x root X E p P B)
    (v : Distance n D t x mask len) (w : Spare n D t H x mask)
    (b : 2 ≤ H)
    (paint : ∀ i : Fin n, mask i.val ≠ true → shade i = rowBits n x.rows i) (h : H ≤ 4*u^4+2) (p₀ : 0 < u) (d : D ≤ u^2) (j : t < D+2) :
    ∀ i ∈ X.zone, i ∉ X.hidden → Sight shade (4*u^4+2) i X.full (8*u^2) :=
  fun i y z => (g.exposed_color v w b paint i y z).extend h (by have := pow_pos p₀ 2; omega)

end

end

end Bound

end NR53.Branched.Rescan.Period
