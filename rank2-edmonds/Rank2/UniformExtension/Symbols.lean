import Rank2.UniformExtension.Model
import Rank2.Extension.Symbols

/-! Actual indexed table in the format used by Extension.load. -/
set_option autoImplicit false
namespace Rank2.UniformExtension

variable {p k d : ℕ}

def matrix (s : Salt p) (k x : ℕ) : Meter (Sq (degree k) ℕ) :=
  let r := symbol s k x
  let t := grid (n:=degree k) (fun i j => ⟨(r.val.label i j).val,8⟩)
  ⟨t.val,r.work+t.work+16*(k+1)⟩

def matrices (p d k : ℕ) [NeZero p] : Meter (Fin d → Sq (degree k) ℕ) :=
  let s := Salt.choose p
  let r := Meter.tab (n:=d) (fun i => matrix s.val k i.val)
  ⟨r.val,s.work+r.work+16⟩

theorem output_val [NeZero p] (a : Fin d) (i j : Fin (degree k)) :
    (matrices p d k).val a i j =
      ((symbol (Salt.choose p).val k a.val).val.label i j).val := by
  simp [matrices,matrix]

theorem output_bound [NeZero p] (hp : p ≤ d) (k : ℕ) :
    (matrices p d k).work ≤ 2000*(d+1)*degree k^3 := by
  have hc (i : Fin d) :
      (matrix (Salt.choose p).val k i.val).work ≤
        symbolTime (degree k)+gridTime (degree k) 8+16*(k+1) := by
    unfold matrix
    dsimp only
    apply Nat.add_le_add_right
    apply Nat.add_le_add (symbol_bound ..)
    apply grid_bound
    exact fun _ _ => le_rfl
  unfold matrices
  dsimp only
  refine (Nat.add_le_add_right (Nat.add_le_add Salt.choose_work (Meter.tab_bound hc)) _).trans ?_
  clear hc
  have hk := degree_ge k
  have h := Nat.mul_le_mul_left d hk
  generalize degree k = n at *
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  unfold symbolTime gridTime
  simp only [Nat.succ_eq_add_one] at h ⊢
  ring_nf at h ⊢
  omega

theorem output_symbols [Fact p.Prime] (hd : d ≤ 2^degree k) :
    Extension.SymbolTable p d (degree k) (matrices p d k).val := by
  obtain ⟨w⟩ := has_model (Salt.chosen (p:=p)) k
  let _ := w.field
  let _ := w.algebra
  let _ : Module.Finite (ZMod p) w.F := Module.Finite.of_basis w.b
  have hr (a : Fin d) :
      (matrices p d k).val a = Extension.coefficients w.b (w.decode a.val) := by
    ext i j
    rw [output_val, w.coeff]
    rfl
  refine ⟨fun a i j => by rw [output_val]; exact ZMod.val_lt _,?_⟩
  intro K L _ _ _ _ f
  let g := f.comp (ZMod.castHom (dvd_refl p) K)
  let _ : Algebra (ZMod p) L := g.toAlgebra
  have hn : Module.finrank (ZMod p) w.F = degree k := by
    rw [Module.finrank_eq_card_basis w.b,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq
    ((AlgHom.card (ZMod p) w.F L).trans hn)).symm
  let U := Algebra.embeddingsMatrixReindex (ZMod p) L w.b e
  have hU : IsUnit U.det := Extension.nonsingular w.b e
  refine ⟨Extension.splitting f U hU,fun i a => e i (w.decode a.val),
    Extension.split_ground f U hU,fun i => (e i).injective.comp (w.distinct d hd),?_⟩
  intro i a
  rw [hr]
  exact Extension.split_see f U hU (Extension.represents w.b e f _) i

end Rank2.UniformExtension
