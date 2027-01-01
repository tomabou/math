import FastLDMI.Arms.Finish.Selected
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {A B Z : LDMI.Mat V K} {s t u N : Finset V} {x y i j : V}
    {b k G m n r : ℕ} {l q : List V} {d : Axis V}
    {g : MM.Kernels} {ε S T C D : ℝ}

/-! # Elementary mask, list, and block-width operations -/

/-- Allocate and clear a dense mask. -/
def blank (d : Axis V) : Result (Finset V) :=
  let m := Emit.fill d false (fun _ => ⟨false,steps [.write]⟩)
  ⟨Emit.bits m.value,m.cost+steps [.read,.jump,.write]⟩

theorem blank_spec (d : Axis V) :
    (blank d).value = ∅ ∧ (blank d).cost ≤ 11+8*d.len := by
  obtain ⟨x,z⟩ := Emit.fill_spec d false (fun _ => ⟨false,steps [.write]⟩) (fun _ => false)
    (fun _ => rfl) (n := 1) (fun _ => le_rfl)
  constructor
  · ext i;simp [blank,x]
  simp only [blank,steps,List.length_cons,List.length_nil] at *
  omega

def members (d : Axis V) (s : Finset V) :=
  Emit.scan d (fun i => ⟨decide (i ∈ s),steps [.read]⟩)

omit [Fintype V] in
theorem members_spec (d : Axis V) (s : Finset V) :
    (members d s).value.toFinset = s ∧ (members d s).value.Nodup ∧
      (members d s).cost ≤ 6+11*d.len := by
  obtain ⟨u,y,z⟩ := Emit.scan_le d (fun i => ⟨decide (i ∈ s),steps [.read]⟩)
    (n := 1) (fun _ => le_rfl)
  refine ⟨?_,y,z⟩
  ext i
  rw [List.mem_toFinset,members,u,decide_eq_true_eq]

def remove (x : V) : List V → Result (List V)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | y :: l =>
    if y = x then ⟨l,steps [.read,.jump,.read,.read,.jump,.read,.write]⟩
    else
      let r := remove x l
      ⟨y :: r.value,r.cost+steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,
        .read,.write,.write,.write]⟩

omit [Fintype V] in
theorem remove_spec (x : V) (z : l.Nodup) :
    (remove x l).value.toFinset = l.toFinset.erase x ∧
    (remove x l).value.Nodup ∧ (remove x l).value.length ≤ l.length ∧
    (remove x l).cost ≤ 3+12*l.length := by
  induction l with
  | nil => simp [remove,steps]
  | cons y l ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp z
    obtain ⟨u,p,q,t⟩ := ih n
    rw [remove]
    by_cases a : y = x
    · subst y;rw [if_pos rfl]
      refine ⟨?_,n,?_,?_⟩
      · ext i
        by_cases r : i = x <;> simp [r,m]
      · simp
      simp [steps];omega
    rw [if_neg a]
    have b : y ∉ (remove x l).value := by
      rw [← List.mem_toFinset,u]
      simp [m]
    refine ⟨?_,List.nodup_cons.mpr ⟨b,p⟩,Nat.succ_le_succ q,?_⟩
    · simp only [List.toFinset_cons,u]
      ext i
      by_cases r : i = y <;> simp [a,r]
    simp only [steps,List.length_cons,List.length_nil];omega

/-- Descend through integers until the square fits, then use its successor.
The integer square root appears only through this scalar scan. -/
def width (m : ℕ) : ℕ → Result ℕ
  | 0 => ⟨1,steps [.read,.jump,.write]⟩
  | i+1 =>
    if (i+1)*(i+1) ≤ m then
      ⟨i+2,steps [.read,.jump,.read,.read,.mul,.read,.jump,.read,.add,.write]⟩
    else
      let q := width m i
      ⟨q.value,q.cost+steps [.read,.jump,.read,.read,.mul,.read,.jump,.read,.add,.jump,.write]⟩

structure Width (m b : ℕ) : Prop where
  pos : 0 < b
  lower : (b-1)^2 ≤ m
  upper : m < b^2

theorem width_spec (m n : ℕ) (q : m < (n+1)^2) :
    Width m (width m n).value ∧ (width m n).cost ≤ 3+11*n := by
  induction n with
  | zero =>
    exact ⟨⟨Nat.succ_pos 0,Nat.zero_le _,q⟩,le_rfl⟩
  | succ i ih =>
    rw [width]
    split
    next h =>
      refine ⟨⟨Nat.succ_pos _,?_,q⟩,?_⟩
      · simpa [sq] using h
      simp [steps];omega
    next h =>
      obtain ⟨u,v⟩ := ih (by rw [sq];omega)
      exact ⟨u,by simp only [steps,List.length_cons,List.length_nil];omega⟩

theorem block_width (n G : ℕ) :
    Width (min G n) (width (min G n) n).value ∧ (width (min G n) n).cost ≤ 3+11*n :=
  width_spec _ _ ((min_le_right G n).trans_lt (by nlinarith))

end
end FastLDMI.Arms.Finish
