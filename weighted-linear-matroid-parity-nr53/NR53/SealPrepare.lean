import NR53.RankEditTrace
import NR53.SealMark

/-! A command records a stable handle. The sole extra cell used to resolve that handle is charged for each insertion. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log.Renew
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
variable {μ : Fin n → ℕ} {l : Fin n} {w : ℕ}

section

def ready (n : ℕ) (t : Book) (e : Edit) :=
  if e.1.1 then prime t n e.2.2.2 else t

def via (n : ℕ) (e : Edit) : Edit := (e.1,e.2.1,true,n)
def step (H n : ℕ) (t : Book) (d : Edit) := Log.step H (ready n t d) (via n d)
def fee (H n : ℕ) (t : Book) (d : Edit) := Log.fee H (ready n t d) (via n d)

def withdrawal (i : Fin n) : Edit := ((false,i.val),false,false,0)
def deposit (σ : Fin n → Bool) (j : Fin n → ℕ) (i : Fin n) : Edit :=
  ((true,i.val),σ i,true,j i)

theorem deposit_eq (H : ℕ) (t : Book) (i : Fin n) (σ : Fin n → Bool) (j : Fin n → ℕ) :
    step H n t (deposit σ j i) = mount H t n i.val (σ i) (j i) ∧
    fee H n t (deposit σ j i) = effort H t.1.1 (loc t.1.1 (j i)) := by
  refine ⟨rfl,?_⟩
  change effort H t.1.1 (point (prime t n (j i)) (true,n)) = _
  rw [prime_point]

theorem fee_pos (H n : ℕ) (t : Book) (e : Edit) : 1 ≤ fee H n t e := Log.fee_pos ..

variable {t₀ : X → Book} {e₀ : X → Edit} {h₀ n₀ : X → ℕ}

theorem paid_step (h : Fixed F h₀) (a : Fixed F n₀) (b : Fixed F t₀) (e : Fixed F e₀)
    (x : I → X) :
    Paid F x (fun i => step (h₀ (x i)) (n₀ (x i)) (t₀ (x i)) (e₀ (x i)))
      (fun i => (fee (h₀ (x i)) (n₀ (x i)) (t₀ (x i)) (e₀ (x i)):ℝ)) := by
  have y := b.fst.pair ((b.snd.fst.put a e.snd.snd.snd).pair b.snd.snd)
  exact Log.paid_step h (e.fst.fst.branch y b)
    (e.fst.pair (e.snd.fst.pair ((Fixed.bit true).pair a))) x

end

/-! The charges for a concatenation use the state produced by its exact prefix. -/
def play (H n : ℕ) (t : Book) : List Edit → Book × ℕ
  | [] => (t,0)
  | d::ds =>
    let y := play H n (step H n t d) ds
    (y.1,fee H n t d+y.2)
def state (H n : ℕ) (t : Book) (ds : List Edit) := (play H n t ds).1
def spent (H n : ℕ) (t : Book) (ds : List Edit) := (play H n t ds).2

@[simp] theorem state_nil (H n : ℕ) (t : Book) : state H n t [] = t := rfl
@[simp] theorem spent_nil (H n : ℕ) (t : Book) : spent H n t [] = 0 := rfl

def walk (H n : ℕ) (t : Book) (ds : List Edit) :=
  scan t (fun j z => step H n z (atEdit ds j))
def localFee (H n : ℕ) (t : Book) (ds : List Edit) (j : ℕ) :=
  fee H n (walk H n t ds j) (atEdit ds j)

theorem walk_succ (H n : ℕ) (t : Book) (d : Edit) (ds : List Edit) (j : ℕ) :
    walk H n t (d::ds) (j+1) = walk H n (step H n t d) ds j := by
  induction j with
  | zero => simp [walk,scan,atEdit]
  | succ j ih =>
    unfold walk at *
    rw [scan,edit_succ,ih];rfl

theorem last (H n : ℕ) (t : Book) (ds : List Edit) :
    walk H n t ds ds.length = state H n t ds := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => rw [List.length_cons,walk_succ,ih];rfl

theorem local_sum (H n : ℕ) (t : Book) (ds : List Edit) :
    ∑ j ∈ range ds.length, localFee H n t ds j = spent H n t ds := by
  induction ds generalizing t with
  | nil => simp
  | cons d ds ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [localFee,walk_succ,edit_succ]
    change (∑ j ∈ range ds.length, localFee H n (step H n t d) ds j) + _ = _
    rw [ih,Nat.add_comm]
    have w : atEdit (d::ds) 0 = d := by simp [atEdit]
    rw [w]
    rfl

/-! Uniform deterministic replay on a random-access array with explicit length and no charge for unused entries. -/
abbrev Scene := ((ℕ × ℕ) × Book) × List Edit
abbrev Input := ((ℕ × ℕ) × Book) × ℕ × Mem Edit
def argument (s : Scene) : Input := (s.1,s.2.length,atEdit s.2)
def total (s : Scene) := spent s.1.1.1 s.1.1.2 s.1.2 s.2+1
def finish (s : Scene) := state s.1.1.1 s.1.1.2 s.1.2 s.2

theorem script_program (F : Type) [Field F] [DecidableEq F] :
    Paid F argument finish (fun s => (total s:ℝ)) := by
  let n := fun s : Scene => s.2.length
  let st := fun s : Scene => walk s.1.1.1 s.1.1.2 s.1.2 s.2
  let T := fun s : Scene => (total s:ℝ)
  let W := fun (s : Scene) j => (localFee s.1.1.1 s.1.1.2 s.1.2 s.2 j:ℝ)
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
    (paid_step r.fst.fst.fst r.fst.fst.snd v.snd (r.snd.snd.get v.fst.snd)
      (fun j : Tick n => ((argument j.1,j.2.val),st j.1 j.2.val)))
  exact p.congr fun i => last ..

end NR53.OrderTree.Log.Renew
