import GMP.Cluster.Inorder.Keys
import GMP.Cluster.Order.Setup

/-!
# Computing the level bound and finishing the ancestor index
-/

namespace GMP.Cluster.Inorder

open GMP.Cost GMP.Reduction.ArrayCode GMP.Cluster.Order

abbrev Source := ℕ × Order.Output

def build (x : Source) :=
  Cost.bind (Outer.bits x.1) fun w =>
  Cost.bind (Cost.add w 2) fun j =>
  make ((x.2.1.2,j),x.2.2.1)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedBuild : Checked F (fun x => keep x (build x)) := by
  have bits := Outer.checkedBits (E := Source) (F := F) (.fst .arg)
  have finish : Checked F (fun z : Source × ℕ => keep z.1
      (Cost.bind (Cost.add z.2 2) fun j =>
        make ((z.1.2.1.2,j),z.1.2.2.1))) := by
    apply letKeep
    · certify_cost
    have mv : Move F (fun z : (Source × ℕ) × ℕ =>
        ((z.1.1.1,z.1.1.2.1,z.1.1.2.2.2),(z.1.1.2.1.2,z.2),z.1.1.2.2.1)) := by certify_cost
    have out : Move F (fun z : (ℕ × (ℕ × ℕ) × Array ℕ) × Data × RMQ =>
        ((z.1.1,z.1.2.1,z.2.1.2,z.1.2.2),z.2.2)) := by certify_cost
    exact .input mv (.output (.frame checkedMake) out)
  exact .pipe bits finish

end Syntax

theorem enough (n : ℕ) : 4*n+1 ≤ 2^(Time.width n+2) := by
  have a : 2*n ≤ 2^Time.width n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have b : 0 < 2^Time.width n := by positivity
  rw [pow_add]
  omega

theorem build_spec {n : ℕ} {t : Order.Output} (size : t.1.2 = 4*n+1)
    (perm : Permutes (4*n+1) (key t.2.1)) :
    let z := build (n,t)
    RMQ.Index (4*n+1) (key t.2.1) (RMQ.score t.2.1) z.1 ∧
      z.2 ≤ 1300*(n+1)*(Time.width n+1) := by
  obtain ⟨eq,c₁⟩ := Outer.bits_spec n
  obtain ⟨idx,c₂⟩ := make_spec perm (enough n)
  simp only [build,Cost.bind,Cost.add,eq,size]
  exact ⟨idx,by nlinarith⟩

end GMP.Cluster.Inorder
