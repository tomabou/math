import NR53.Route
import NR53.BranchesPaid
import NR53.ServiceFee

/-! The guard reads the measured distance. A stopped or crossing
block copies the old state handle. A continuing block computes all
its new coordinates by the proved block update. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {b u v : Answer} {f : Service F} {y : Fragment}
variable [DecidableEq F] {W : Input F → ℝ} {s : ℝ} {I : Type*} {Z : I → ℝ}
namespace Charged
variable (z : Charged s W f)
include z

theorem paid_offer (x : I → Input F) (b : I → Answer) (L : I → ℕ) (u : I → Answer)
    (y : I → Fragment) (o : ∀ i, Offers (f.capacity (x i).rows) (x i) (u i) (y i)) (p : ∀ i, 0 < (x i).rows)
    (le : ∀ i, usage (f.capacity (x i).rows) (x i) (b i) (L i) (y i) * W (x i) ≤ Z i) :
    Paid F (fun i => (x i,b i,L i,u i,Swap.data (x i) (u i),y i))
      (fun i => encode (x i) (offer (x i) (b i) (L i) (u i) (y i))) Z := by
  have c (i) : W (x i) ≤ Z i :=
    (le_mul_of_one_le_left (zero_le_one.trans (z.one (p i))) (use_pos _ _ _ _ _)).trans (le i)
  have h : Budget Z := fun i => (z.one (p i)).trans (c i)
  let a := fun i => (x i,b i,L i,u i,Swap.data (x i) (u i),y i)
  have t := Paid.input (F := F) (T := Z) (a := a)
  have d := t.snd.snd
  have v := d.snd.snd.snd
  have w := (t.fst.fst.snd.pair (t.snd.fst.fst.pair v.snd.snd.fst)).seq
    (paid_delta x b (fun i => (y i).2.2) h (fun i => (z.pairs (p i)).trans (c i)))
  have g := Fixed.var (F := F) (X := ℕ × ℕ × ℕ)
  have j := (v.fst.pair (d.fst.pair w)).thenFixed
    ((g.fst.eq (.num 0)).either (g.snd.fst.atMost g.snd.snd)) h
  let yes := fun i => halt (x i) (b i) (L i) (y i)
  apply Paid.split (p := yes) h j
  · let D := {i // yes i = true}
    have k := (Fixed.bit (F := F) true).paid a h
    have r := ((k.pair (d.snd.fst.pair v.snd.snd)).pair d.snd.snd.fst).pull
      (fun i : D => i.val)
    apply r.congr
    intro i;rw [offer,ite_eq_left i.property];rfl
  · let D := {i // yes i ≠ true}
    have r (i : D) :
        (1+(width (y i):ℝ)/Real.sqrt (x i).rows)*W (x i) ≤ Z i.val := by
      have q := le i.val
      unfold usage at q
      rw [ite_eq_right i.property] at q
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (zero_le_one.trans (z.one (p i)))).trans q
    have next := ((t.fst.pair (d.snd.fst.pair (d.snd.snd.fst.pair v.snd.snd))).pull
      (fun i : D => i.val)).seq
      (z.paid_change (I := D) (fun i => x i) (fun i => u i) (fun i => y i)
        (fun i => b i) (fun i => L i) (fun i => o i) (fun i => i.property) (fun i => p i) r)
    have k := (Fixed.bit (F := F) false).paid a h
    have m := (k.pair (v.snd.snd.pair v.snd.snd)).pull (fun i : D => i.val)
    apply (m.pair next).congr
    intro i;rw [offer,ite_eq_right i.property];rfl

end Charged
end Route
end NR53.Ordinary
