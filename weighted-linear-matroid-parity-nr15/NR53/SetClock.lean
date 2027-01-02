import NR53.LeafFees
import NR53.CeilingCost

/-! Compute an adequate horizon from the input. Each axis of
a successful test is charged at most once, even with shared hubs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} 
  {x x' : Packet F} {a : Desk F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {y : Drive F} {z : MapData F} {A : (startHubs R y).Resolution}
  {g : Guide A} {t : ℕ}

variable {v : Fin n → F} {r u : ℤ}
variable {k : ℕ}

def purse (x : Packet F) :=
  x.1.2.1.natAbs + totalN x.1.1.1.1.1 (fun i => (x.1.1.2 i).natAbs)

def schedule (x : Packet F) (L : ℕ) : Packet F :=
  let q := L+L+2
  ((x.1.1,x.1.2.1,q,fun _ => q),x.2)

def minimumFees (x : Packet F) := readAll (schedule x (purse x)) (purse x)

def accepts (R : Hubs D H) (x : Packet F) (k : ℕ) (w : ℤ) :=
  ∃ T, R.success (trialRow n x k) T ∧ ∑ i ∈ T, pairPrice R (evalAt n x.1.1.2) i = w

omit [DecidableEq F] [Fintype U] in
theorem port_sum {T : Finset U} (h : R.success v T) (p : Fin n → ℤ) :
    ∑ i ∈ T, pairPrice R p i ≤ ∑ i, ((p i).natAbs:ℤ) := by
  classical
  have e : ∑ i ∈ T, pairPrice R p i = ∑ i : Ports T, p (R.port T i) := by
    rw [← sum_attach,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool,add_comm]; rfl
  rw [e]
  calc
    _ ≤ ∑ i : Ports T, ((p (R.port T i)).natAbs:ℤ) := by
      exact sum_le_sum (fun _ _ => by omega)
    _ = ∑ i ∈ univ.image (R.port T), ((p i).natAbs:ℤ) :=
      by rw [sum_image h.inj.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

omit [DecidableEq F] [Fintype U] in
theorem purse_bound (q : OnRoot R x.1) (i : Fin n) :
    -(purse x:ℤ) ≤ evalAt n x.1.1.2 i - x.1.2.1 := by
  unfold purse
  rw [q.data.length,totalN]
  have e := single_le_sum (f := fun j : Fin n => (x.1.1.2 j.val).natAbs)
    (fun i _ => Nat.zero_le _) (mem_univ i)
  unfold evalAt
  omega

theorem minimum_correct [Fintype H] (q : OnRoot R x.1) (a : NoInside R D.B)
    (b : k < x.2.1) : Trials.Good (accepts R x k) (minimumFees x k) := by
  let v := schedule x (purse x)
  have g : OnRoot R v.1 := ⟨q.data,q.pair,q.base,q.same⟩
  have e : accepts R x k = fees R (seedParts R v.1) (trialRow n v k) := by
    funext w; exact propext (leaf_fees _ _ _ _ w).symm
  rw [e]
  refine read_correct (M := purse x) g (fun _ => le_rfl) (seed_sound a) b
    (fun i _ => purse_bound q i) le_rfl ?_
  rw [← e]
  rintro w ⟨T,m,rfl⟩
  apply (port_sum m _).trans
  unfold purse
  rw [q.data.length,totalN,Nat.cast_add,Nat.cast_sum]
  exact le_add_of_nonneg_left (by positivity)

end NR53.Front
