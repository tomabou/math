import GMP.Cluster.Inorder.Answer
import GMP.Cluster.RMQ.Sparse

/-!
# Scalar construction of the inorder index
-/

namespace GMP.Cluster.Inorder

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode GMP.Cluster.Order

abbrev Data := (ℕ × ℕ) × Table

def readKey (m : Table) (i : ℕ) :=
  Cost.bind (Cost.read m i nullNode) fun u =>
  branch (Cost.eq u.left 0) (fun _ =>
    Cost.bind (Cost.mul 2 u.first) fun y => Cost.sub y 1) fun _ =>
  Cost.bind (Cost.read m u.right nullNode) fun v =>
  Cost.bind (Cost.mul 2 v.first) fun y => Cost.sub y 2

def keys (s : Data) :=
  Cost.bind (Cost.add s.1.1 1) fun len =>
  fill 0 len (readKey s.2)

def make (s : Data) : Run RMQ :=
  Cost.bind (keys s) fun a =>
  Cost.bind (invert s.1.1 (readKey s.2)) fun rev =>
  Cost.bind (RMQ.directory s.1.1) fun l =>
  Cost.bind (RMQ.sparse (s.1,s.2,rev)) fun t =>
  ret (a,l,t)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem readsKey : Reads F readKey := by unfold Reads; certify_cost

theorem checkedKeys : Checked F (fun s => keep s (keys s)) := by
  have sweep := checkedFill (n := fun z : Data × ℕ => z.2) (d := fun _ => 0)
    (.snd .arg) (by certify_cost) ((readsKey (F := F)).focus (.snd (.fst .arg)))
  unfold keys
  apply letKeep
  · certify_cost
  exact .output sweep (.split .fst .arg)

theorem checkedMake : Checked F (fun s => keep s (make s)) := by
  have rev := checkedInvert (n := fun z : Data × Array ℕ => z.1.1.1) (by certify_cost)
    ((readsKey (F := F)).focus (.snd (.fst .arg)))
  have mv : Move F (fun z : (Data × Array ℕ) × Array ℕ => (z,z.1.1.1.1)) := by
    certify_cost
  have directory := Checked.input mv (.frame (RMQ.checkedDirectory (F := F)))
  have mv₂ : Move F (fun z : ((Data × Array ℕ) × Array ℕ) × ℕ × RMQ.Rows =>
      ((z.1.1.2,z.2.2),z.1.1.1.1,z.1.1.1.2,z.1.2)) := by certify_cost
  have finish : Move F (fun z : (Array ℕ × RMQ.Rows) × RMQ.Data × RMQ.Rows =>
      ((z.2.1.1,z.2.1.2.1),z.1.1,z.1.2,z.2.2)) := by certify_cost
  exact .pipe checkedKeys (.pipe rev (.pipe directory
    (.pipe (.input mv₂ (.frame RMQ.checkedSparse)) (.value finish))))

end Syntax

theorem readKey_spec (m : Table) (i : ℕ) :
    (readKey m i).1 = key m i ∧ (readKey m i).2 ≤ 9 := by
  have rd (x) : Cost.read m x nullNode = (atNode m x,1) := rfl
  by_cases test : (atNode m i).left = 0 <;>
    simp [readKey,Cost.bind,rd,branch,Cost.eq,test,Cost.mul,Cost.sub,key]

theorem keys_spec (m : Table) (K J : ℕ) :
    let z := keys ((K,J),m)
    (∀ i, Valid K i → load z.1 i = key m i) ∧ z.2 ≤ 21+16*K := by
  obtain ⟨_,get,c⟩ := fill_spec (n := K+1) (g := readKey m) 0
    (fun i _ => (readKey_spec m i).2)
  simp only [keys,Cost.bind,Cost.add]
  refine ⟨?_,by omega⟩
  intro i hi
  rw [load,get i (Nat.lt_succ_of_le hi.2),Option.getD_some,(readKey_spec m i).1]

theorem make_spec {m : Table} {K J : ℕ} (p : Permutes K (key m)) (enough : K ≤ 2^J) :
    let z := make ((K,J),m)
    RMQ.Index K (key m) (RMQ.score m) z.1 ∧ z.2 ≤ 100*(K+1)*(J+1) := by
  obtain ⟨addr,c₁⟩ := keys_spec m K J
  obtain ⟨inv,c₂⟩ := invert_spec (key := readKey m) p (fun i _ => (readKey_spec m i).1)
    (fun i _ => (readKey_spec m i).2)
  obtain ⟨dir,c₃⟩ := RMQ.directory_spec K
  obtain ⟨tab,c₄⟩ := RMQ.sparse_spec J m inv
  simp only [make,Cost.bind,ret]
  exact ⟨⟨addr,dir,⟨J,enough,tab⟩⟩,by nlinarith⟩

end GMP.Cluster.Inorder
