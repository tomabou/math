import FastLDMI.Conjugate.Hold
import FastLDMI.Peel.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Conjugate
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}
open Peel Crossing
variable {J : Finset (Fin k)} {a b : Fin k} {U : Finset V} {v : Axis V}

def earlier (k t : ℕ) := univ.filter fun i : Fin k => i.val < t

theorem prod_prefix (r : Path P U s) (t : ℕ) (z : t ≤ k) :
    r.L t = Peel.prod s (earlier k t) * r.L 0 := by
  induction t with
  | zero => simp [earlier]
  | succ t ih =>
    let a : Fin k := ⟨t,z⟩
    have d : earlier k (t+1) = insert a (earlier k t) := by
      ext i; simp only [earlier,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]; dsimp [a];omega
    have b : ∀ i ∈ earlier k t, i < a := fun _ j => (mem_filter.mp j).2
    rw [(r.step a).matrix,d,Peel.prod_cons b,Matrix.mul_assoc,← ih (by omega)]
    rfl

theorem product (r : Path P U s) : r.L k = Peel.prod s univ * r.L 0 := by
  simpa [earlier] using prod_prefix r k le_rfl

theorem prod_unit (r : Path P U s) (J : Finset (Fin k)) : IsUnit (Peel.prod s J).det := by
  induction J using Finset.induction_on_max with
  | h0 => simp
  | step a J p ih => rw [Peel.prod_cons p,det_mul];exact (Veil.act_unit (r.step a)).mul ih

theorem stable (r : Path P U s) (h : ∀ i ∈ J, ¬Mark s D i) : Hold D (Peel.prod s J) := by
  induction J using Finset.induction_on_max with
  | h0 => rw [Peel.prod_empty];exact one_hold _
  | step i J p ih =>
    rw [Peel.prod_cons p]
    have a := r.step i
    exact (fan_hold (o:=s i) ⟨Subset.rfl,a.hub,Veil.pivot a,fun _ x => a.mask x⟩
      (h _ (mem_insert_self ..))).mul (ih fun _ u => h _ (mem_insert_of_mem u))

theorem equal (h : ∀ i ∈ J, Veil.act (E i) = Veil.act (s i)) : Peel.prod E J = Peel.prod s J := by
  induction J using Finset.induction_on_max with
  | h0 => simp
  | step i J p ih =>
    rw [Peel.prod_cons p,Peel.prod_cons p,h _ (mem_insert_self ..),ih (fun _ u => h _ (mem_insert_of_mem u))]

theorem highlight (v : Axis V) (a : Fin k) :
    a ∈ active s D 0 v.len ↔ Mark s D a := by
  simp only [active,mem_filter,mem_univ,true_and,Peel.marked,Nat.zero_le,Mark]
  simp [v.length_eq,card_le_univ]

theorem split (r : Path P U s) (v : Axis V) (D : Finset V) :
    Peel.prod s univ = Peel.prod s (active s D 0 v.len) * Peel.prod s (univ \ active s D 0 v.len) := by
  have e : ∀ a ∈ univ \ active s D 0 v.len, ∀ b ∈ univ ∩ active s D 0 v.len, b ≤ a →
      Disjoint (s a).scope (s b).scope := by
    intro a p b q y
    obtain ⟨i,x⟩ := (highlight v b).mp (mem_inter.mp q).2
    apply Finset.disjoint_left.mpr
    intro j t z
    apply (mem_sdiff.mp p).2
    exact (highlight v _).mpr ⟨i,inter_subset_inter_left (r.laminar y z t) x⟩
  simpa only [univ_inter] using split_prod r e

end
end FastLDMI.Conjugate
