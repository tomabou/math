import FastLDMI.Arms.Coordinates.Array

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # Packing a working subset without scanning the ambient axes -/

def point (d : Axis V) (s : Finset V) := (compact (order d s)).result

def hubLookup (h : V → V) (l : List V) (p : Fin l.length → V)
    (i : Fin l.length) : Measured (Fin l.length) :=
  let k := seek (h (p i)) l
  ⟨if m : k.result < l.length then ⟨k.result,m⟩ else i,
    k.time+steps [.read,.read,.read,.read,.jump,.read,.read,.jump,.write]⟩

def packed (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    Measured (Scan.Data (Fin l.length) K) :=
  let p := compact l
  let g := table l.length (hubLookup h l p.result)
  let r := table l.length (fun i => Measured.mk (f (p.result i)) (steps [.read,.read,.read]))
  let w := table l.length (fun i => table l.length (fun j =>
    Measured.mk (B (p.result i) (p.result j)) (steps [.read,.read,.read,.read,.read])))
  ⟨⟨g.result,Matrix.of w.result,r.result⟩,p.time+g.time+r.time+w.time+
    steps [.read,.read,.jump,.read,.jump,.read,.jump,.read,.jump,.write,.write,.write]⟩

abbrev part (d : Axis V) (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K) :=
  (packed h B f (order d s)).result

section
omit [Fintype V]

theorem packed_time (h : V → V) (B : Matrix V V K) (f : V → K) (l : List V) :
    (packed h B f l).time ≤ 100*(l.length+1)^2 := by
  have e : (table l.length (hubLookup h l (compact l).result)).time ≤
      3+(9+(3+10*l.length+9))*l.length := by
    apply table_bound
    intro i
    exact Nat.add_le_add_right (seek_time _ _) _
  simp only [packed,compact_time,table_time,steps,List.length_cons,List.length_nil,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [table_time] at e
  nlinarith

theorem packed_mat : (part d h B s f).B = mat B (point d s) := by
  simp [part,packed,table_result,point,mat]

theorem packed_c : (part d h B s f).c = f ∘ point d s := by
  simp [part,packed,table_result,point,Function.comp_def]

theorem frame (d : Axis V) (w : Whole h s) (b : Binary h) (B : Matrix V V K) (f : V → K) :
    Frame h (part d h B s f).hub s (point d s) := by
  refine ⟨?_,?_,?_⟩
  · rw [point,compact_result]
    intro i j e
    exact Fin.ext (by rw [← List.get_idxOf (order_nodup d s) i,e,
      List.get_idxOf (order_nodup d s) j])
  · ext v
    rw [point,compact_result,mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact mem_order.mp (List.get_mem _ _)
    intro m
    have t : (order d s).idxOf v < (order d s).length :=
      List.idxOf_lt_length_iff.mpr (mem_order.mpr m)
    exact ⟨⟨_,t⟩,mem_univ _,List.getElem_idxOf t⟩
  intro i
  have n := w.atHead b (mem_order.mp ((order d s).get_mem i))
  have e := List.idxOf_lt_length_iff.mpr (mem_order (d := d) |>.mpr n)
  simp only [point,compact_result,part,packed,table_result,hubLookup,seek_result,dif_pos e]
  exact List.getElem_idxOf e

end

end FastLDMI.Arms.Coordinates
