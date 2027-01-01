import FastLDMI.Blocking.Pipe.Scalar.Series

/-! The number of full batches is charged to the input size. Each list pays for at most one partially filled batch. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

variable {f : List V → Result (List W)} {mapCell : V → W}

theorem series_step (h : BlockRule b n f mapCell) (x : V) (xs : List V) (m : ℕ) :
    (series b f (m+1) (x::xs)).cost ≤
    180*n + (series b f m ((x::xs).drop b)).cost := by
  have a := front_cost b (x::xs)
  have e : ((x::xs).take b).length ≤ b := List.length_take_le ..
  have z := h.cost _ e
  have c := concat_cost (f ((x::xs).take b)).value (series b f m ((x::xs).drop b)).value
  have t : (f ((x::xs).take b)).value.length ≤ b := by rw [h.value _ e,List.length_map];exact e
  have := h.positive
  have := h.enough
  simp only [series,front_value]
  scalar_charges

theorem series_bill (h : BlockRule b n f mapCell) (xs : List V) (m : ℕ) :
    (series b f m xs).cost * b ≤ 200*n*(xs.length+b) := by
  have bn := h.enough
  have bp := h.positive
  have e (u : ℕ) : u ≤ n*u := Nat.le_mul_of_pos_left _ (by omega)
  have eb := e b
  induction m generalizing xs with
  | zero =>
    have k : (series b f 0 xs).cost ≤ 5 := by simp only [series];scalar_charges
    refine (Nat.mul_le_mul_right b k).trans ?_
    rw [Nat.mul_add (200*n),Nat.mul_assoc 200 n b]
    omega
  | succ m ih =>
    cases xs with
    | nil =>
      have k := Nat.mul_le_mul_right b (series_nil b (m+1) f)
      rw [List.length_nil,zero_add,Nat.mul_assoc]
      omega
    | cons x xs =>
      let l := x::xs
      have t := Nat.mul_le_mul_right b (series_step h x xs m)
      refine t.trans ?_
      rw [Nat.add_mul]
      by_cases k : l.length ≤ b
      · have p : (x::xs).drop b = [] := List.drop_eq_nil_of_le k
        rw [p,Nat.mul_add (200*n),Nat.mul_assoc 200 n b,Nat.mul_assoc 180 n b]
        have z := Nat.mul_le_mul_right b (series_nil b m f)
        omega
      have p : (l.drop b).length + b = l.length := by
        rw [List.length_drop,Nat.sub_add_cancel (by omega)]
      have z := ih (l.drop b)
      rw [p] at z
      rw [Nat.mul_add (200*n),Nat.mul_assoc 200 n b,Nat.mul_assoc 180 n b]
      unfold l at z
      omega

theorem batches_spec (h : BlockRule b n f mapCell) (xs : List V) :
    (batches b f xs).value = xs.map mapCell ∧
    (batches b f xs).cost * b ≤ 250*n*(xs.length+b) := by
  have t := series_bill h xs xs.length
  simp only [batches,length_value]
  refine ⟨series_value h xs _ le_rfl,?_⟩
  have a := Nat.mul_le_mul_right b (length_time xs)
  have e := Nat.mul_le_mul_left xs.length h.enough
  have g := h.positive
  have z := h.enough
  have p : b ≤ n*b := Nat.le_mul_of_pos_left _ (by omega)
  simp only [Nat.add_mul,Nat.mul_assoc 8,Nat.mul_assoc 200,Nat.mul_assoc 250,Nat.mul_add n] at a t ⊢
  rw [Nat.mul_comm xs.length n] at e
  scalar_charges

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
