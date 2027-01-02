import NR53.HIEntry
import UMP.HIMergeSolver

/-! Mathematical specification of a full ordinary HI pass. The
probe estimate is kept separate from any running time statement. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset Matrix
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {a : Roster}
open UMP.HI.Reverse
variable [DecidableEq F] {x : State F}

def pass (x : State F) (k : ℕ) :=
  schedule (UMP.Stored.pack (initial x)) (2*x.1.pairs+x.1.rows) k

def answer (x : State F) : ℕ × Answer :=
  match (pass x (x.1.rows/2)).1 with
  | .done _ => (x.1.rows+1,x.2)
  | .hit t _ y z =>
    let K := project (x.1.decode x.2.1) t y z
    let T := singles x \ spent (t.path y ++ t.path z)
    (distance (x.1.decode x.2.1) K,output K T)

theorem probes (h : Valid x) (k : ℕ) :
    (pass x k).2 ≤ 3*(2*x.1.pairs)*x.1.rows :=
  (schedule_frozen (completed.mp h)
    ((UMP.Stored.unpack_pack (initial x)).trans (initial_eq h))
    (Nat.le_add_right (2*x.1.pairs) x.1.rows) k).1

theorem pass_ok (h : Valid x) : Len.Report x x.1.rows (answer x) := by
  let a := completed.mp h
  have good := (UMP.Stored.unpack_pack (initial x)).trans (initial_eq h)
  have bound := Nat.le_add_right (2*x.1.pairs) x.1.rows
  unfold answer
  cases q : (pass x (x.1.rows/2)).1 with
  | done t =>
    have post := (schedule_frozen a good bound (x.1.rows/2)).2
    unfold pass at q
    rw [q] at post
    have rd : UMP.Layers.Ready x.1.matrix (x.1.rows/2) (x.1.decode x.2.1) := post.2.2.2.2
    have opt := rd.optimal (by simp only [UMP.Layers.skip,decide_eq_true_eq]; omega)
    exact ⟨le_rfl,no_more h opt _,fun b => (Nat.not_succ_le_self _ b).elim,fun _ => rfl⟩
  | hit t j y z =>
    let K := project (x.1.decode x.2.1) t y z
    let T := singles x \ spent (t.path y ++ t.path z)
    obtain ⟨sh,g,_⟩ := UMP.HI.Carry.schedule_hit a good bound q
    obtain ⟨aug,lo,hi⟩ := shortest h sh g (show T ⊆ singles x from sdiff_subset)
    have hi' : distance (x.1.decode x.2.1) K ≤ x.1.rows := (Nat.le_succ _).trans hi
    refine ⟨hi'.trans (Nat.le_succ _),lo,fun _ => ?_,fun v => (hi'.not_gt v).elim⟩
    obtain ⟨eq,es⟩ := output_ok x.1 K T
    change Len.Gain x (distance (x.1.decode x.2.1) K) (output K T)
    rw [Len.Gain,eq,es]
    exact ⟨aug,rfl⟩

def first (F : Type) [Field F] [DecidableEq F] : Route.First F :=
  ⟨answer,fun _ h _ => pass_ok h⟩

end NR53.Ordinary.HI
