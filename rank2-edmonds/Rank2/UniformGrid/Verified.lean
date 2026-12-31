import Rank2.UniformGrid.Program
import Rank2.UniformElim.Verified
import Rank2.PolynomialCost

/-! Size-independent, executable rank and canonical support. This
direct variant is exponential only in the number of variables. The
charge includes all generated plans, matrix entries, tag copies,
comparisons and the final mask. -/
set_option autoImplicit false
namespace Rank2.UniformGrid
open UniformMM
open UniformDense (fillW)
variable {m n p b C : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Data n p m K} {g : Gauge K} {B : Config} {D s : ℝ}

noncomputable def cost (D s : ℝ) := 1600 + D*2^s

theorem cost_pos (hD : 0 < D) (s : ℝ) : 0 < cost D s := by unfold cost; positivity

theorem nat_cost (n p m : ℕ) (D s : ℝ) :
    bound D s n p m ≤
      3^m * (1600*(extent n p m * extent n p m) + ⌊D*(radius n p m:ℝ)^s⌋₊) := by
  let N := extent n p m
  have hn : 0 < N := by unfold N extent; omega
  have hm : m ≤ N := by unfold N extent; omega
  have hsq := Nat.le_mul_of_pos_right N hn
  have h₁ : widthAt n m ≤ 2*N := by unfold widthAt N extent;omega
  have h₂ : widthAt p m ≤ 2*N := by unfold widthAt N extent;omega
  have h₃ : price n p m ≤ 500*(N*N) := by
    have hu := Nat.mul_le_mul h₁ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right (66+13) h₂) 9) 13)
    unfold price fillW
    rw [show 2*N*(2*N*(66+13)+9+13) = 316*(N*N)+44*N by ring] at hu
    omega
  let setup := 16 + (fillW m 2+4+(4+(fillW m 8+4+10)))
  have hd : setup + (fee D s n p m+8+overhead m) ≤
      1600*(N*N)+⌊D*(radius n p m:ℝ)^s⌋₊ := by
    unfold setup fillW fee overhead
    omega
  have hu := Nat.le_mul_of_pos_left setup (show 0 < 3^m by positivity)
  apply le_trans _ (Nat.mul_le_mul_left (3^m) hd)
  rw [Nat.mul_add]
  have hv := budget_bound m (fee D s n p m) m
  unfold bound
  unfold setup at *
  omega

theorem real_cost (hs : 2 < s) (hD : 0 < D) (n p m : ℕ) :
    (bound D s n p m:ℝ) ≤ cost D s * 3^m * (extent n p m:ℝ)^s := by
  let N := extent n p m
  have hN : 0 < N := by unfold N extent; omega
  have hr : radius n p m ≤ 2*N := by unfold radius N extent;omega
  have hh := Elim.square_le hN hs.le
  have hu : (radius n p m:ℝ)^s ≤ ((2:ℝ)*N)^s :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hu
  have hw := (Nat.floor_le (show 0 ≤ D*(radius n p m:ℝ)^s by positivity)).trans
    (mul_le_mul_of_nonneg_left hu hD.le)
  apply (Nat.cast_le (α:=ℝ) |>.mpr (nat_cost n p m D s)).trans
  push_cast
  rw [mul_comm (cost D s),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change 1600*((N:ℝ)*N) + _ ≤ cost D s * (N:ℝ)^s
  unfold cost
  linarith

theorem run_ok (hs : 2 < s) (hD : 0 < D) (he : UniformElim.Solves B C D s)
    (ha : Pencil.InputBound g b a) :
    let r := run B (height g) a
    r.val.1 = Pencil.rank a (Support.all m) ∧ Pencil.First a r.val.2.get ∧
      (r.work:ℝ) ≤ cost D s * 3^m * (extent n p m:ℝ)^s ∧
      r.peak ≤ limit C (extent n p m) b := by
  have h := complete he ha
  exact ⟨h.val.1,h.val.2,(Nat.cast_le.mpr h.work).trans (real_cost hs hD n p m),h.peak⟩

def Solves (B : Config) (C : ℕ) (D s : ℝ) : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] {n p m b : ℕ} {a : Data n p m K} {g : Gauge K},
    Pencil.InputBound g b a →
    let r := run B (height g) a
    r.val.1 = Pencil.rank a (Support.all m) ∧ Pencil.First a r.val.2.get ∧
      (r.work:ℝ) ≤ D*3^m*(extent n p m:ℝ)^s ∧ r.peak ≤ limit C (extent n p m) b

theorem of_elimination (hs : 2 < s) (hD : 0 < D) (he : UniformElim.Solves B C D s) :
    Solves B C (cost D s) s := fun h => run_ok hs hD he h

theorem speed {ε : ℝ} (he : 0 < ε) :
    ∃ (B : Config) (C : ℕ) (D : ℝ), 0 < C ∧ 0 < D ∧ Solves B C D (9/4+ε) := by
  obtain ⟨B,C,D,hC,hD,h⟩ := UniformElim.speed he
  exact ⟨B,C,_,hC,cost_pos hD _,of_elimination (by linarith) hD h⟩

theorem rational {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∃ (C : ℕ) (D : ℝ), 0 < C ∧ 0 < D ∧
      Solves (squareConfig u v hu hv) C D (9/4+(u:ℝ)/v) := by
  obtain ⟨C,D,hC,hD,h⟩ := UniformElim.rational hu hv
  have ht : 0 < (u:ℝ)/v := by positivity
  exact ⟨C,_,hC,cost_pos hD _,of_elimination (by linarith) hD h⟩

theorem Solves.output (h : Solves B C D s) (ha : Pencil.InputBound g b a) :
    (solve B a).1 = Pencil.rank a (Support.all m) ∧ Pencil.First a (solve B a).2.get := by
  unfold solve
  rw [(run_same B _ (height g) a).val]
  exact ⟨(h ha).1,(h ha).2.1⟩

theorem Solves.plain (h : Solves B C D s) (a : Data n p m K) :
    let r := run B (fun _ => 0) a
    r.val.1 = Pencil.rank a (Support.all m) ∧ Pencil.First a r.val.2.get ∧
      (r.work:ℝ) ≤ D*3^m*(extent n p m:ℝ)^s := by
  have ht := h (a:=a) (g:=none) (b:=0)
    ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
  exact ⟨ht.1,ht.2.1,ht.2.2.1⟩

theorem Solves.witness (h : Solves B C D s) (a : Data n p m K) :
    Pencil.Witness a (solve B a).1 (solve B a).2.get := by
  have ht := h.plain a
  unfold solve
  rw [ht.1]
  exact ht.2.1.optimal.witness

open Polynomial

theorem poly {α : Type} {L N t : α → ℕ} (C : ℕ) (hN : Poly L N) (ht : Poly L t) :
    Poly L (fun x => limit C (N x) (t x)) := by
  have hh := (Poly.const L 4).mul ((Poly.const L 2).mul hN)
  have hb := ht.add (Poly.const L 5)
  exact hb.add (hh.gauss hb ((Poly.const L C).mul hh))

theorem polynomial (C : ℕ) :
    ∃ P : ℕ[X], ∀ m b : ℕ, limit C (extent (4*m) (4*m) m) b ≤ P.eval (m+b) := by
  let L := fun x : ℕ × ℕ => x.1+x.2
  have h₁ : Poly L Prod.fst := Poly.basic fun _ => Nat.le_add_right ..
  have h₂ : Poly L Prod.snd := Poly.basic fun _ => Nat.le_add_left ..
  have hh := (Poly.const L 4).mul h₁
  obtain ⟨P,hP⟩ := poly C ((((Poly.const L 1).add hh).add hh).add h₁) h₂
  exact ⟨P,fun m b => hP (m,b)⟩

end Rank2.UniformGrid
