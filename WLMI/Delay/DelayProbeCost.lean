import WLMI.Algebra.DelayShapes
import WLMI.Distances.SketchPool

/-! # Amortized update theorem, with room to rebuild an auxiliary table -/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}
open MM Model
variable {t : ℕ}

theorem query_le (hr : 0 < r) : queryBill (outer r) (inner r) ≤ 500000*r := by
  have h := product_hi hr
  have he := outer_hi hr
  have hi := inner_le r
  unfold queryBill; ring_nf at *
  omega

theorem base_le (hr : 0 < r) : baseFee (outer r) (inner r) ≤ 5000000*r := by
  have h := product_hi hr
  have he := outer_hi hr
  have hi := inner_le r
  unfold baseFee pushBill
  ring_nf at *
  omega

theorem prep_le (hr : 0 < r) (hn : r ≤ n) :
    1000*(r+n+inner r+1)*(outer r+1) ≤ 3000000000*n*outer r := by
  have he := outer_hi hr
  have hi := inner_le r
  have ho := outer_pos r
  calc
    _ ≤ 1000*(1027*n)*(2*outer r) := by gcongr <;> omega
    _ = 2054000*n*outer r := by ring
    _ ≤ _ := by gcongr; decide

theorem initial_le (hr : 0 < r) (hn : r ≤ n) :
    blankBill r n (outer r) (inner r)+6 ≤ 4000000000*n*r := by
  have he := outer_hi hr
  have hi := inner_le r
  unfold blankBill
  calc
    _ ≤ 100*(1027*n)*(1025*r)+6 := by gcongr <;> omega
    _ ≤ _ := by have := Nat.mul_pos (hr.trans_le hn) hr; ring_nf at *; omega

def small (F : Shapes) (r n : ℕ) := saveBill r n (outer r) (inner r)
  (F.small n r) (F.small n r) (F.small n r)
def big (F : Shapes) (r n : ℕ) := flushBill r n (outer r) (inner r)
  (F.small n r) (F.small n r) (F.large n r)
def rate (F : Shapes) := (3000001000+4*F.rate)*32
def levy (F : Shapes) (r n : ℕ) := rate F*n*MM.root r

theorem small_le (F : Shapes) (hr : 0 < r) (hn : r ≤ n) :
    small F r n ≤ inner r * levy F r n := by
  have hu : outer r ≤ scale r ^ 8 := scale_le r (by decide)
  have he := (prep_le hr hn).trans (Nat.mul_le_mul_left (3000000000*n) hu)
  calc
    _ ≤ (3000001000+4*F.rate)*n*scale r ^ 8 := by
      unfold small saveBill Shapes.small
      ring_nf at he ⊢
      omega
    _ = inner r * ((3000001000+4*F.rate)*n*scale r^5) := by unfold MM.inner; ring
    _ ≤ inner r * ((3000001000+4*F.rate)*n*(32*MM.root r)) := by
      gcongr; exact scale_mid hr
    _ = _ := by unfold levy rate; ring

theorem big_le (F : Shapes) (hr : 0 < r) (hn : r ≤ n) :
    big F r n ≤ outer r * levy F r n := by
  have hm : scale r ^ 8 ≤ scale r ^ 11 := scale_le _ (by decide)
  have hu : outer r ≤ scale r ^ 11 := scale_le r (by decide)
  have he := (prep_le hr hn).trans (Nat.mul_le_mul_left (3000000000*n) hu)
  have hc : F.small n r ≤ F.large n r := Nat.mul_le_mul_left _ hm
  have hd : r ≤ scale r ^ 11 := (scale_lo r).trans (scale_le _ (by decide))
  have ha : 100*(r+1)*(n+1) ≤ 400*n*scale r^11 := by
    calc
      _ ≤ 100*(2*scale r^11)*(2*n) := by gcongr <;> omega
      _ = _ := by ring
  calc
    _ ≤ (3000001000+4*F.rate)*n*scale r ^ 11 := by
      unfold big flushBill
      unfold Shapes.large at *
      ring_nf at ha hc he ⊢
      omega
    _ = outer r * ((3000001000+4*F.rate)*n*scale r^5) := by unfold outer; ring
    _ ≤ outer r * ((3000001000+4*F.rate)*n*(32*MM.root r)) := by
      gcongr; exact scale_mid hr
    _ = _ := by unfold levy rate; ring

variable [DecidableEq K]
abbrev Dict (K : Type) (r n : ℕ) := Store K r n (outer r) (inner r)

def updateCode (F : Shapes) (hr : 0 < r) (hn : r ≤ n) :
    Meter K (fun z : Dict K r n × Fin r × Fin n => next z.1 z.2.1 z.2.2)
      (fun z => baseFee (outer r) (inner r)+fee z.1 (small F r n) (big F r n)) :=
  nextCode (smallMiddle F hr hn) (smallLeft F hr hn) (smallRight F hr hn)
    (fullRight F hr hn) (outer_pos _) (inner_pos _)

end WLMI.Delay
end

/-!
# Queries on linear combinations of columns and rows

A sum of materialized columns needs just r entries. For rows we also
keep the same sum of unit vectors, to evaluate the identity term of U.
-/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}

abbrev Source (K : Type) (r n : ℕ) := Vec K n × Vec K r

def slotCol (v : Vec K r) : Option (Item K r n) → K
  | none => 0
  | some (i,_,_,_) => v i

def slotRow (v : Source K r n) : Option (Item K r n) → K
  | none => 0
  | some (i,e,a,b) => a * v.1 e + b * v.2 i

def onCol (p : AtRow K r n k l) : Vec K r →+ K where
  toFun v := v p.2 + p.1.P.row p.2 ⬝ᵥ (fun t => slotCol v (p.1.items t))
  map_zero' := by
    have he (t : Fin k) : slotCol (0 : Vec K r) (p.1.items t) = 0 := by
      cases p.1.items t <;> rfl
    simp [dotProduct,he]
  map_add' u v := by
    have he (t : Fin k) :
        slotCol (u+v) (p.1.items t) = slotCol u (p.1.items t) + slotCol v (p.1.items t) := by
      cases p.1.items t <;> simp [slotCol]
    simp only [dotProduct,he,mul_add,sum_add_distrib,Pi.add_apply]
    ring

def onRow (p : AtCol K r n k l) : Source K r n →+ K where
  toFun v := v.1 p.2 + (fun t => slotRow v (p.1.items t)) ⬝ᵥ p.1.Q.col p.2
  map_zero' := by
    have he (t : Fin k) : slotRow (0 : Source K r n) (p.1.items t) = 0 := by
      cases p.1.items t <;> simp [slotRow]
    simp [dotProduct,he]
  map_add' u v := by
    have he (t : Fin k) :
        slotRow (u+v) (p.1.items t) = slotRow u (p.1.items t) + slotRow v (p.1.items t) := by
      cases p.1.items t <;> simp [slotRow,mul_add]; ring
    simp only [dotProduct,he,add_mul,sum_add_distrib,Prod.fst_add,Pi.add_apply]
    ring

def row (A : Mat K r n) (i : Fin r) : Source K r n :=
  (A.row i,fun j => if i = j then 1 else 0)

variable {z : Box K r n k l} {s t : ℕ} {M : Mat K r n}

theorem Ready.column (h : Ready z s t M) (i : Fin r) (e : Fin n) :
    onCol (z,i) (z.A.col e) = M i e := by
  have he (j : Fin k) : slotCol (z.A.col e) (z.items j) = z.V j e := by
    unfold Box.V; cases z.items j <;> rfl
  rw [← h.left]; simp only [Matrix.add_apply, Matrix.mul_apply,onCol,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,dotProduct,he,Matrix.row_apply,Matrix.col_apply]

theorem Ready.row_eval (h : Ready z s t M) (i : Fin r) (e : Fin n) :
    onRow (z,e) (row z.A i) = M i e := by
  have he (j : Fin k) : slotRow (row z.A i) (z.items j) = z.U i j := by
    unfold Box.U
    cases hw : z.items j <;> simp [slotRow,row,leftEntry]
  rw [← h.right]; simp only [Matrix.add_apply, Matrix.mul_apply,onRow,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,dotProduct,he,Matrix.col_apply]; rfl

end WLMI.Delay
end

/-! # Each masked test reads only the pending slots and two short products -/
noncomputable section
namespace WLMI.Delay
open Gauss Finset Matrix Function
variable {K : Type} [Field K] {r n k l m a b : ℕ}
open Model Model.Build
variable [DecidableEq K] {X : Type} {t d : ℕ}

def rowCode : Build K (fun z : Mat K r n × Fin r => row z.1 z.2) (20+40*r) := by
  apply Build.limit
  · unfold row
    apply pair
    · apply getRow <;> scalar
    · apply table; apply Build.cond
      · scalar
      · exact atom .kone
      · exact atom .kzero
  · norm_num; ring_nf; omega

def slotColCode : Build K (fun z : Vec K r × Option (Item K r n) =>
    slotCol z.1 z.2) 30 := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Vec K r × Option (Item K r n) => z.2)
      (f := fun _ => (0 : K)) (g := fun z t => z.1 t.1)
      (atom .snd) (atom .kzero) _).equal _
    rotate_left 1
    · scalar
    · intro z; cases z.2 <;> rfl
  · decide

def slotRowCode : Build K (fun z : Source K r n × Option (Item K r n) =>
    slotRow z.1 z.2) 120 := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Source K r n × Option (Item K r n) => z.2)
      (f := fun _ => (0 : K)) (g := fun z t => t.2.2.1 * z.1.1 t.2.1 + t.2.2.2 * z.1.2 t.1)
      (atom .snd) (atom .kzero) _).equal _
    rotate_left 1
    · scalar
    · intro z; cases z.2 <;> rfl
  · decide

def probeFee (k l : ℕ) := 100 + queryBill k l + 300*k

def colTest : Build K (fun z : AtRow K r n k l × Vec K r => onCol z.1 z.2)
    (probeFee k l) := by
  apply Build.limit
  · apply kadd (f := fun z : AtRow K r n k l × Vec K r => z.2 z.1.2)
      (g := fun z => z.1.1.P.row z.1.2 ⬝ᵥ fun t => slotCol z.2 (z.1.1.items t))
    · scalar
    · apply Build.seq (q := dotCode) (f := fun z : AtRow K r n k l × Vec K r =>
        (z.1.1.P.row z.1.2,fun t : Fin k => slotCol z.2 (z.1.1.items t)))
      apply pair ((atom .fst).seq leftQuery)
      apply table
      apply Build.seq (q := slotColCode)
        (f := fun z : (AtRow K r n k l × Vec K r) × Fin k => (z.1.2,z.1.1.1.items z.2))
      unfold Box.items; scalar
  · unfold probeFee; ring_nf; omega

def rowTest : Build K (fun z : AtCol K r n k l × Source K r n => onRow z.1 z.2)
    (probeFee k l) := by
  apply Build.limit
  · apply kadd (f := fun z : AtCol K r n k l × Source K r n => z.2.1 z.1.2)
      (g := fun z => (fun t => slotRow z.2 (z.1.1.items t)) ⬝ᵥ z.1.1.Q.col z.1.2)
    · scalar
    · apply Build.seq (q := dotCode) (f := fun z : AtCol K r n k l × Source K r n =>
        (fun t : Fin k => slotRow z.2 (z.1.1.items t),z.1.1.Q.col z.1.2))
      apply pair
      · apply table
        apply Build.seq (q := slotRowCode)
          (f := fun z : (AtCol K r n k l × Source K r n) × Fin k => (z.1.2,z.1.1.1.items z.2))
        unfold Box.items; scalar
      · exact (atom .fst).seq rightQuery
  · unfold probeFee; ring_nf; omega

def vzero : Build K (fun _ : X => (0 : Vec K k)) (1+k*40) := by
  apply Build.limit
  · apply table; exact atom .kzero
  · omega

def columns : Sketch.Interface K (Vec K r) (AtRow K r n k l) (1+r*40) (probeFee k l) :=
  ⟨onCol,vplus,vzero,colTest⟩

def rows : Sketch.Interface K (Source K r n) (AtCol K r n k l) (30+40*(n+r)) (probeFee k l) := by
  refine ⟨onRow,?_,?_,rowTest⟩
  · apply Build.limit
    · exact pair ((pair (atom .fst).proj₁ (atom .snd).proj₁).seq vplus)
        ((pair (atom .fst).proj₂ (atom .snd).proj₂).seq vplus)
    · ring_nf; omega
  · apply Build.limit
    · exact pair vzero vzero
    · ring_nf; omega

open MM

theorem probe_le (hr : 0 < r) : probeFee (outer r) (inner r) ≤ 1000000*r := by
  have := query_le hr
  have := outer_hi hr
  unfold probeFee
  omega

end WLMI.Delay
end
