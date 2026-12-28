import GMP.Cluster.RMQ.Expand

/-!
# From an inverse key map to the sparse table

The lowest level copies a depth and its source node into each
inorder position. All higher-level storage is included in the
initial allocation.
-/

namespace GMP.Cluster.RMQ

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode GMP.Cluster.Order

abbrev Data := (ℕ × ℕ) × Table × Array ℕ

def score (m : Table) (i : ℕ) := (atNode m i).depth

def seed (s : Data) (x : ℕ) : Run Interval :=
  branch (Cost.le x s.1.1) (fun _ =>
    Cost.bind (Cost.read s.2.2 x 0) fun i =>
    Cost.bind (Cost.read s.2.1 i nullNode) fun u =>
    ret (u.depth,i)) (fun _ => ret (0,0))

def capacity (K J : ℕ) :=
  Cost.bind (Cost.add J 1) fun height =>
  Cost.bind (Cost.add K 1) fun stride =>
  Cost.mul height stride

def initial (s : Data) :=
  Cost.bind (capacity s.1.1 s.1.2) fun len =>
  fill (0,0) len (seed s)

def sparse (s : Data) :=
  Cost.bind (initial s) fun a =>
  expand s.1.1 s.1.2 a

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem readsSeed : Reads F seed := by unfold Reads; certify_cost

theorem checkedInitial : Checked F (fun s => keep s (initial s)) := by
  have allocAll := checkedFill (n := fun z : Data × ℕ => z.2) (d := fun _ => (0,0))
    (.snd .arg) (by certify_cost) ((readsSeed (F := F)).focus (.fst .arg))
  unfold initial
  apply letKeep
  · certify_cost
  exact .output allocAll (.split .fst .arg)

theorem checkedSparse : Checked F (fun s => keep s (sparse s)) := by
  have mv : Move F (fun z : Data × Rows => (z.1,z.1.1,z.2)) := by certify_cost
  exact .pipe checkedInitial (.input mv (.output (.frame checkedExpand) (.split .arg .snd)))

end Syntax

variable {K J x : ℕ} {m : Table} {rev : Array ℕ} {g : ℕ → ℕ}

theorem capacity_eq (K J : ℕ) : capacity K J = (offset K (J+1),5) := rfl

theorem seed_eq (h : x ≤ K) :
    seed ((K,J),m,rev) x = ((score m (load rev x),load rev x),6) := by
  simp only [seed,branch,Cost.le,h,decide_true,ite_true,Cost.bind,ret]
  rfl

theorem seed_cost (s : Data) (x : ℕ) : (seed s x).2 ≤ 6 := by
  by_cases fit : x ≤ s.1.1 <;>
    simp [seed,branch,Cost.le,fit,Cost.bind,Cost.read,ret]

theorem initial_spec (J : ℕ) (m : Table) (h : Inverse K g rev) :
    let z := initial ((K,J),m,rev)
    z.1.size = offset K (J+1) ∧ Level K g (score m) z.1 0 K ∧
      z.2 ≤ 9+13*offset K (J+1) := by
  obtain ⟨sz,get,c⟩ := fill_spec (n := offset K (J+1)) (g := seed ((K,J),m,rev))
    (0,0) (fun x _ => seed_cost _ x)
  simp only [initial,Cost.bind,capacity_eq]
  refine ⟨sz,?_,by omega⟩
  intro x hx _
  have lt : x < offset K (J+1) := by
    have hi := hx.2
    rw [offset_succ K J]
    omega
  obtain ⟨i,eq⟩ := h.right hx
  rw [show offset K 0+x = x by simp [offset],cell,get x lt,Option.getD_some,
    seed_eq hx.2,pow_zero]
  exact Minimum.one h.perm i eq

theorem sparse_spec (J : ℕ) (m : Table) (h : Inverse K g rev) :
    let z := sparse ((K,J),m,rev)
    Built K g (score m) z.1 J ∧ z.2 ≤ 40*(K+1)*(J+1) := by
  obtain ⟨sz,start,c₁⟩ := initial_spec J m h
  obtain ⟨endTable,c₂⟩ := expand_spec start sz
  simp only [sparse,Cost.bind]
  refine ⟨endTable,?_⟩
  unfold offset at c₁
  nlinarith

end GMP.Cluster.RMQ
