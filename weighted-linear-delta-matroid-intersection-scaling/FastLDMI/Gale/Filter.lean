import FastLDMI.Gale.Group

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f : V → K} {n m b : ℕ}
open Arms.Coordinates
open Dag Scalar Scan Arms.ScanView
variable {D : Scan.Data V K} {T : Scan.State V K} {x : V → K} {d : Axis V}
    {H : Finset V} {l r : List V} {p : V} {P : List (Site V K)}


/-- Evaluate a scalar predicate at each address, writing both its mask
and its sorted sparse list. The two representations carry the same set. -/
def write (p : V → Measured Bool) : List V → Measured (List V)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | i :: l =>
    let b := p i
    let z := write p l
    ⟨if b.result then i::z.result else z.result,
      b.time + z.time + steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,.write,
        .read,.jump,.read,.write,.write,.add,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem write_time {p : V → Measured Bool} (l : List V) (u : ∀ i, (p i).time ≤ b) :
    (write p l).time ≤ 3 + l.length*(b+16) := by
  induction l with
  | nil => simp [write,steps]
  | cons i l ih =>
    have := u i
    simp only [write,steps,List.length_cons,List.length_nil,Nat.succ_mul]
    omega

omit [Fintype V] [DecidableEq V] in
theorem write_val (p : V → Measured Bool) (l : List V) :
    (write p l).result = l.filter (fun i => (p i).result) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [write,List.filter_cons,ih]

def indices (d : Axis V) (T : Scan.State V K) :=
  write (fun i => ⟨decide (T.tag i = i ∧ T.mode i ≠ .off),
    steps [.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.jump,.write]⟩)
    d.indices

def residue (d : Axis V) (T : Scan.State V K) (s : Finset V) :=
  write (fun i => ⟨decide (i ∈ s ∧ T.mode i = .off),
    steps [.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.jump,.write]⟩)
    d.indices

omit [Field K] in
theorem idx (d : Axis V) (T : Scan.State V K) :
    (indices d T).result = order d (roots T) := by
  simp [indices,write_val,order,ScanView.roots,Scan.State.active]

theorem res {e : Proper D} (q : T.Closed e.model) (d : Axis V) (s : Finset V) (i : V) :
    i ∈ (residue d T s).result.toFinset ↔ i ∈ s ∧ dark (site D T) (roots T) i := by
  simp only [List.mem_toFinset,residue,write_val,List.mem_filter,d.contains,
    true_and,decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨?_,dark_off q⟩
  intro y j m k
  exact (mem_roots.mp m).2 ((mode_eq (mem_site.mp k) m).symm.trans y)

omit [Fintype V] [Field K] in
theorem idx_time (d : Axis V) (T : Scan.State V K) :
    (indices d T).time ≤ 3 + d.len*28 :=
  write_time _ (b := 12) (fun _ => le_rfl)

omit [Fintype V] [Field K] in
theorem res_time (d : Axis V) (T : Scan.State V K) (s : Finset V) :
    (residue d T s).time ≤ 3 + d.len*28 :=
  write_time _ (b := 12) (fun _ => le_rfl)


end
end FastLDMI.Gale
