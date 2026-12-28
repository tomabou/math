import GMP.Screen.Run

/-! # Count the chosen pairs and test the forest bound -/

namespace GMP.Screen

open GMP.Execution GMP.Reduction.ArrayCode

abbrev Answer := GMP.Input × Array Bool
abbrev Counter := (Answer × ℕ) × ℕ

def countStep : P (ℕ × Counter) Counter :=
  .bind (.read .bit (.snd (.fst (.fst (.snd .arg)))) (.fst .arg) (flag false)) <|
  .branch (.value .bit (.snd .arg))
    (.bind (.idx .add (.snd (.snd (.fst .arg))) (number 1))
      (.value (.split (.comp .fst (.comp .snd .fst)) .arg)))
    (.value (.comp .fst .snd))

def count : P Counter Counter :=
  .loop (.snd (.fst .arg)) countStep

def full (n m q : ℕ) : Bool := decide (m ≤ q) || decide (n ≤ 2*q+2)

def test : T Counter Bool :=
  .bind (.idx .le (.snd (.fst .arg)) (.snd .arg)) <|
  .bind (.idx .mul (number 2) (.snd (.fst .arg))) <|
  .bind (.idx .add (.snd .arg) (number 2)) <|
  .bind (.idx .le (.fst (.fst (.fst (.fst (.fst (.fst (.fst .arg))))))) (.snd .arg)) <|
  .disj (.snd (.fst (.fst (.fst .arg)))) (.snd .arg)

def check : P Answer (Answer × Bool) :=
  .bind (.size (.snd .arg)) <|
  .input (.save .index (number 0)) <|
  .pipe count <|
  .bind test <|
  .value (.split (.comp .fst .fst) .arg)

theorem test_run (z : Counter) :
    val test z = (full z.1.1.1.1 z.1.2 z.2,9) := rfl

theorem count_step (z : Counter) (i : ℕ) :
    run countStep (i,z) =
      if z.1.1.2[i]?.getD false then ((z.1,z.2+1),5) else (z,3) := by
  have read : val (.read .bit (.snd (.fst (.fst (.snd .arg)))) (.fst .arg)
      (flag false)) (i,z) = (z.1.1.2[i]?.getD false,1) := rfl
  have bit (b : Bool) : val (.value .bit (.snd .arg)) ((i,z),b) = (b,0) := rfl
  simp only [countStep,run_bind,read,Cost.bind,run_branch,bit,Cost.branch]
  cases z.1.1.2[i]?.getD false <;> rfl

variable {m : ℕ}

def before (J : Finset (Fin m)) (i : ℕ) := J.filter fun j => j.val < i

theorem bump (J : Finset (Fin m)) (i : ℕ) (h : i < m) :
    (before J (i+1)).card =
      if (GMP.mask J)[i]?.getD false then (before J i).card+1 else (before J i).card := by
  let j : Fin m := ⟨i,h⟩
  have hit : (GMP.mask J)[i]?.getD false = true ↔ j ∈ J := by
    simpa only [decode_mask] using (GMP.mem_decode (GMP.mask J) j).symm
  by_cases b : j ∈ J
  · have eq : before J (i+1) = insert j (before J i) := by
      ext k
      simp only [before,Finset.mem_filter,Finset.mem_insert]
      have id : k = j ↔ k.val = i := Fin.ext_iff
      by_cases e : k = j
      · subst k
        simp [b,j]
      have ne := mt id.mpr e
      rw [or_iff_right e]
      exact and_congr_right fun _ => by omega
    have miss : j ∉ before J i := by simp [before,j]
    rw [ite_eq_left (hit.mpr b),eq,Finset.card_insert_of_notMem miss]
  have eq : before J (i+1) = before J i := by
    ext k
    simp only [before,Finset.mem_filter]
    apply and_congr_right
    intro hk
    have ne : k.val ≠ i := fun e => b ((show k = j from Fin.ext e) ▸ hk)
    omega
  rw [ite_eq_right (mt hit.mp b),eq]

theorem counted (x : GMP.Input) (J : Finset (Fin m)) :
    let z := ((x,GMP.mask J),m)
    (run count (z,0)).1 = (z,J.card) ∧ (run count (z,0)).2 ≤ 1+7*m := by
  let z := ((x,GMP.mask J),m)
  let ok := fun (i : ℕ) (w : Counter) => w = (z,(before J i).card)
  have base : ok 0 (z,0) := by simp [ok,before]
  have step (i : ℕ) (hi : i < m) (w : Counter) (hw : ok i w) :
      ok (i+1) (run countStep (i,w)).1 ∧ (run countStep (i,w)).2 ≤ 5 := by
    rw [show w = _ from hw,count_step]
    simp only [ok,z,bump J i hi]
    split <;> exact ⟨rfl, by dsimp only; omega⟩
  obtain ⟨v,c⟩ := loop_bound (body := fun i s => run countStep (i,s)) ok base step
  have eq : before J m = J := Finset.filter_true_of_mem fun j _ => j.isLt
  dsimp only [ok] at v
  rw [eq] at v
  simp only [count,run_loop,ReadView.run]
  exact ⟨v,by simpa only [Nat.mul_comm] using c⟩

theorem check_run (x : GMP.Input) (J : Finset (Fin m)) :
    let z := (x,GMP.mask J)
    (run check z).1 = (z,full x.1 m J.card) ∧ (run check z).2 ≤ 14+7*m := by
  obtain ⟨v,c⟩ := counted x J
  have sz : val (.size (.snd .arg)) (x,GMP.mask J) = (m,1) := by
    change ((GMP.mask J).size,1) = _
    rw [GMP.size_mask]
  simp only [check,run_bind,run_input,run_pipe,Cost.bind,sz,Transfer.run,ReadView.run,number,
    v,test_run,run_value,Cost.ret]
  exact ⟨trivial,by omega⟩

end GMP.Screen
