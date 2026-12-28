import GMP.Near.Bins.Directory
import GMP.Near.Fixed.Pipeline

/-!
# Building a bucket index from three checked expressions
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode GMP.Near.Fixed

variable {X F : Type} [Field F] [DecidableEq F] {n B : X → ℕ} {d : X → Digit}
    {key : X × ℕ → ℕ}

theorem checkedGroup (hn : View F n) (hb : View F B) (hd : ReadDigit F d) :
    Checked F (fun x => keep x (group (n x) (B x) (d x))) := by
  have ids := checkedIds (m := fun z : X × ℕ => n z.1) (.comp (.fst .arg) hn)
  have gr := Shell.checkedGroup (E := (X × ℕ) × Array ℕ)
    (hd.focus (.fst (.fst .arg))) (.snd .arg) (.snd (.fst .arg))
  unfold group
  exact letKeep (.idx .add hb (.lit .index 1))
    (.pipe ids (.output gr (.split (.comp .fst .fst) .arg)))

def directory (len : Formula F n) (width : Formula F B)
    (digit : Formula F key) (x : X) :=
  Cost.bind (len.run x) fun a =>
  Cost.bind (width.run x) fun b =>
  group a b (fun i => digit.run (x,i))

theorem checkedDirectory (len : Formula F n) (width : Formula F B) (digit : Formula F key) :
    Checked F (fun x => keep x (directory len width digit x)) := by
  have hd : ReadDigit F (fun x : X => fun i => digit.run (x,i)) := digit.check
  have last := checkedGroup (X := (X × ℕ) × ℕ) (.snd (.fst .arg)) (.snd .arg)
    (hd.focus (.fst (.fst .arg)))
  unfold directory
  exact letKeep len.check (letKeep (.input (.fst .arg) width.check)
    (.output last (.split (.comp .fst .fst) .arg)))

theorem directory_spec (len : Formula F n) (width : Formula F B) (digit : Formula F key) :
    ∃ C, ∀ x, Fits (n x) (B x) (fun i => key (x,i)) →
       let z := directory len width digit x
       Grouped (n x) (B x) (fun i => key (x,i)) z.1 ∧ z.2 ≤ C*(n x+B x+1) := by
  obtain ⟨L,l⟩ := len.bounded
  obtain ⟨M,m⟩ := width.bounded
  obtain ⟨R,r⟩ := digit.bounded
  let C := L+M+3*R+55
  refine ⟨C,?_⟩
  intro x fit
  have := l x
  have := m x
  obtain ⟨ok,pay⟩ := group_spec (d := fun i => digit.run (x,i)) fit
    (fun i => digit.value _) (fun i _ => r _)
  simp only [directory,Cost.bind,len.value,width.value]
  refine ⟨ok,?_⟩
  have items : n x*(3*R+43) ≤ C*n x := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by unfold C; omega)
  have bins := Nat.mul_le_mul_right (B x) (show 22 ≤ C by unfold C; omega)
  rw [Nat.mul_add C (_+_),Nat.mul_one,Nat.mul_add C]
  have base : L+M+55 ≤ C := by unfold C; omega
  omega

end GMP.Near.Bins
