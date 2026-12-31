import NR53.RankEditTrace
import NR53.RankEditStep

/-! Execution reads a single command at a time. The real loop visits exactly the states used in the reference fee sum. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
variable {T₀ : I → ℝ} {x₀ : I → X} {t₀ : X → Book} {q₀ : X → Anchor}
  {e₀ : X → Edit} {h₀ : X → ℕ}

def atEdit (ds : List Edit) (j : ℕ) : Edit :=
  if h : j < ds.length then ds[j] else ((false,0),false,false,0)
def walk (H : ℕ) (t : Book) (ds : List Edit) :=
  scan t (fun j z => step H z (atEdit ds j))
def localFee (H : ℕ) (t : Book) (ds : List Edit) (j : ℕ) :=
  fee H (walk H t ds j) (atEdit ds j)

theorem edit_succ (d : Edit) (ds : List Edit) (j : ℕ) :
    atEdit (d::ds) (j+1) = atEdit ds j := by
  by_cases e : j < ds.length <;> simp [atEdit,e]

theorem walk_succ (H : ℕ) (t : Book) (d : Edit) (ds : List Edit) (j : ℕ) :
    walk H t (d::ds) (j+1) = walk H (step H t d) ds j := by
  induction j with
  | zero => simp [walk,scan,atEdit]
  | succ j ih =>
    unfold walk at *
    rw [scan,edit_succ,ih];rfl

theorem last (H : ℕ) (t : Book) (ds : List Edit) :
    walk H t ds ds.length = state H t ds := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => rw [List.length_cons,walk_succ,ih];rfl

theorem local_sum (H : ℕ) (t : Book) (ds : List Edit) :
    ∑ j ∈ range ds.length, localFee H t ds j = spent H t ds := by
  induction ds generalizing t with
  | nil => simp
  | cons d ds ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [localFee,walk_succ,edit_succ]
    change (∑ j ∈ range ds.length, localFee H (step H t d) ds j) + _ = _
    rw [ih,Nat.add_comm]
    have w : atEdit (d::ds) 0 = d := by simp [atEdit]
    rw [w]
    rfl

/-! An amortized loop over the packed script. The stored length, command lookup and branching costs are all included. -/
abbrev Scene := (ℕ × Book) × List Edit
abbrev Input := (ℕ × Book) × ℕ × Mem Edit
def argument (s : Scene) : Input := (s.1,s.2.length,atEdit s.2)
def total (s : Scene) := spent s.1.1 s.1.2 s.2+1
def finish (s : Scene) := state s.1.1 s.1.2 s.2

theorem script_program (F : Type) [Field F] [DecidableEq F] :
    Paid F argument finish (fun s => (total s:ℝ)) := by
  let n := fun s : Scene => s.2.length
  let st := fun s : Scene => walk s.1.1 s.1.2 s.2
  let T := fun s : Scene => (total s:ℝ)
  let W := fun (s : Scene) j => (localFee s.1.1 s.1.2 s.2 j:ℝ)
  have h : Budget T := by intro i;simp [T,total]
  have u (s : Scene) (j : ℕ) (_ : j < n s) : 1 ≤ W s j :=
    by unfold W localFee;exact_mod_cast fee_pos ..
  have o (s : Scene) : ∑ j ∈ range (n s), W s j ≤ (1:ℕ)*T s := by
    unfold W n T total
    rw [← Nat.cast_sum,local_sum,Nat.cast_one,one_mul]
    exact Nat.cast_le.mpr (Nat.le_succ _)
  have v := Fixed.var (F:=F) (X:=(Input × ℕ) × Book)
  have r := v.fst.fst
  have s := Paid.input (F:=F) (a:=argument) (T:=T)
  have p := Paid.amortized (s:=st) h u 1 o s.snd.fst s.fst.snd
    (paid_step r.fst.fst v.snd (r.snd.snd.get v.fst.snd)
      (fun j : Tick n => ((argument j.1,j.2.val),st j.1 j.2.val)))
  exact p.congr fun i => last ..

end NR53.OrderTree.Log
