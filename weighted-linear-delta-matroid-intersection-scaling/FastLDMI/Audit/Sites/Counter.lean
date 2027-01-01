import FastLDMI.Audit.Sites.Many

/-!
A local coordinate axis can be created by decrementing a counter.
The type casts along the tail erase to the same indices. This builds
the actual two contiguous runs of indices used for the many-source
order, including the zero-width case. Every iteration writes one cell.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Lane
variable {A : Type}

def countdown : (n : ℕ) → (Fin n → A) → List A → Measured (List A)
  | 0,_,l => ⟨l,steps [.read,.jump]⟩
  | n+1,f,l =>
    let y := countdown n (fun i => f i.castSucc) (f (Fin.last n)::l)
    ⟨y.result,y.time+steps [.read,.jump,.add,.read,.write,.write]⟩

theorem countdown_exact (n : ℕ) (f : Fin n → A) (l : List A) :
    countdown n f l = ⟨(List.finRange n).map f ++ l,2+n*6⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [countdown,ih,List.finRange_succ_last]
    simp [List.map_map,Function.comp_def,steps,Nat.add_mul,Nat.add_assoc]

def orderedAddresses (l : List V) (n : ℕ) :=
  let y := countdown n (fun i => pos (A:=TJ.Queue.Start l) i) []
  let z := countdown l.length (fun i => src (I:=Fin n) (OrderDual.toDual i)) y.result
  (⟨z.result,y.time+z.time⟩ : Measured (List (Idx (TJ.Queue.Start l) (Fin n))))

theorem orderedAddresses_exact [Fintype V] (l : List V) (n : ℕ) :
    let o := BuildMany.order l n
    orderedAddresses l n = ⟨o.axis.indices,4+o.axis.len*6⟩ := by
  simp only [orderedAddresses,countdown_exact,List.append_nil,Axis.length_eq,
    TJ.Queue.card,BuildMany.card_start,Fintype.card_fin]
  exact congrArg₂ Measured.mk rfl (by omega)

theorem singleAddresses_exact (n : ℕ) :
    countdown n id [] = ⟨(TF.standardOrder n).axis.indices,2+n*6⟩ := by
  rw [countdown_exact,List.map_id,List.append_nil]
  rfl

end FastLDMI.Audit.Sites
