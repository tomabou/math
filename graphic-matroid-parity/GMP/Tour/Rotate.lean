import GMP.Tour.Rotation

/-!
# Materializing the local rotations in linear time
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

def insertToken (home : Digit) (V i : ℕ) (a : Array ℕ) :=
  Cost.bind (Cost.add V i) fun t =>
  Cost.bind (home t) fun v =>
  Cost.bind (Cost.read a v 0) fun old =>
  Cost.bind (Cost.write a t old) fun a => Cost.write a v t

def rotate (home : Digit) (V L : ℕ) :=
  Cost.bind (Cost.sub L V) fun n =>
  Cost.bind (tabulate L ret) fun a =>
  loop n (insertToken home V) a

section Syntax

variable {E F : Type} [Field F] [DecidableEq F] {home : E → Digit} {V L : E → ℕ}

theorem checkedInsertToken (hh : ReadDigit F home) (hv : View F V) :
    Checked F (fun z : ℕ × E × Array ℕ => keep z.2.1 (insertToken (home z.2.1)
      (V z.2.1) z.1 z.2.2)) := by
  unfold insertToken
  apply letKeep
  · exact .idx .add (.comp (.fst (.snd .arg)) hv) (.fst .arg)
  apply letKeep
  · exact .input (.pair (.fst (.snd (.fst .arg))) (.snd .arg)) hh
  apply letKeep
  · certify_cost
  have mv : Move F (fun z : (((ℕ × E × Array ℕ) × ℕ) × ℕ) × ℕ =>
      ((z.1.1.1.2.1,z.1.1.2,z.1.2),z.1.1.1.2.2)) := by certify_cost
  have first := Checked.update .index mv (.snd (.fst (.fst .arg))) (.snd .arg)
  exact .pipe first (.update .index (.split .fst .arg)
    (.snd (.snd (.fst .arg))) (.fst (.snd (.fst .arg))))

theorem checkedRotate (hh : ReadDigit F home) (hv : View F V) (hl : View F L) :
    Checked F (fun z => keep z (rotate (home z) (V z) (L z))) := by
  unfold rotate
  apply letKeep
  · exact .idx .sub hl hv
  have work := checkedLoop (E := E × ℕ) (body := fun i z => insertToken (home z.1) (V z.1) i)
    (.snd .arg) (checkedInsertToken (hh.focus (.fst .arg)) (.comp (.fst .arg) hv))
  exact .pipe (checkedIds (.comp (.fst .arg) hl)) (.output work (.split .fst .arg))

end Syntax

variable {L V i c : ℕ} {home : ℕ → ℕ} {a : Array ℕ} {d : Digit}

theorem insertToken_step (r : Rotation V (V+i) home (load a)) (size : a.size = L)
    (hi : V+i < L) (hv : home (V+i) < V) (eq : (d (V+i)).1 = home (V+i))
    (cost : (d (V+i)).2 ≤ c) :
    let z := insertToken d V i a
    z.1.size = L ∧ Rotation V (V+(i+1)) home (load z.1) ∧ z.2 ≤ c+8 := by
  have rd : Cost.read a (home (V+i)) 0 = (load a (home (V+i)),1) := rfl
  simp only [insertToken,Cost.bind,Cost.add,eq,rd,Cost.write,Array.size_setIfInBounds,size]
  refine ⟨trivial,?_,by omega⟩
  rw [← Nat.add_assoc]
  refine (r.grow hv).replace ?_
  intro x _
  rw [load_write _ _ _ _ (by rw [Array.size_setIfInBounds,size]; omega),
    load_write _ _ _ _ (by omega),splice]
  split_ifs <;> first | rfl | omega

theorem rotate_spec (size : V ≤ L) (vertices : ∀ x < V, home x = x)
    (fit : ∀ x < L, home x < V) (eq : ∀ x < L, (d x).1 = home x)
    (price : ∀ x < L, (d x).2 ≤ c) :
    let z := rotate d V L
    z.1.size = L ∧ Rotation V L home (load z.1) ∧ z.2 ≤ 7+L*(c+17) := by
  let P := fun i (a : Array ℕ) => a.size = L ∧ Rotation V (V+i) home (load a)
  obtain ⟨ids,c₀⟩ := ids_spec L
  have init : P 0 (tabulate L ret).1 := by
    refine ⟨by rw [← Array.length_toList,ids,List.length_range],(Rotation.initial vertices).replace ?_⟩
    intro x hx
    rw [load,← Array.getElem?_toList,ids,List.getElem?_range]
    simp; exact hx.trans_le size
  have step (i) (hi : i < L-V) a (ok : P i a) :
      P (i+1) (insertToken d V i a).1 ∧ (insertToken d V i a).2 ≤ c+8 := by
    have lt : V+i < L := by omega
    obtain ⟨sz,r,c⟩ := insertToken_step ok.2 ok.1 lt (fit _ lt) (eq _ lt) (price _ lt)
    exact ⟨⟨sz,r⟩,c⟩
  obtain ⟨ok,c₁⟩ := loop_bound P init step
  have done := ok.2
  rw [Nat.add_sub_of_le size] at done
  refine ⟨ok.1,done,?_⟩
  simp only [rotate,Cost.bind,Cost.sub]
  have limit := Nat.mul_le_mul_right (c+8+2) (Nat.sub_le L V)
  rw [show c+17 = c+8+2+7 by omega,Nat.mul_add L (c+8+2)]
  omega

end GMP.Tour
