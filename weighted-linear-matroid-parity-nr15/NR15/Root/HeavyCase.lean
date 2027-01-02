import NR15.Root.PartRun
import NR15.Root.SeatEnter

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable {x : TF.Request F} {G : Finset I} {ρ : I → ℕ} {a b : ℕ} {d : Bool}
local notation "sz" => Fintype.card I
local notation "unit" => insert i G
local notation "side" => univ \ insert i G

abbrev Hinge (F : Type) := Seed F × ℕ
def inner (v : Seed F) (a : ℕ) := extract (source v) fun i => decide (up v i = a)
def outer (v : Seed F) (a : ℕ) := extract (source v) fun i => decide (up v i ≠ a)
def single (F : Type) [Field F] (l : Stack) (a : ℕ) : Inventory F :=
  (1,fun _ => (l,false,a,fun _ => 0))

theorem quick_inner : Quick F (fun x : Hinge F => (source x.1).1)
    (fun x => inner x.1 x.2) :=
  Stack.paid_take (fun x => x) (by circuit)
    (show Fixed F (fun x : Hinge F × ℕ => decide (up x.1.1 x.2 = x.1.2)) by circuit)
    (Quick.unit _) (fun _ => by simp)

theorem quick_outer : Quick F (fun x : Hinge F => (source x.1).1)
    (fun x => outer x.1 x.2) :=
  Stack.paid_take (fun x => x) (by circuit)
    (show Fixed F (fun x : Hinge F × ℕ => decide (up x.1.1 x.2 ≠ x.1.2)) by circuit)
    (Quick.unit _) (fun _ => by simp)

def raised (F : Type) [Field F] [DecidableEq F] : Job F (Hinge F) (Inventory F) :=
  ((Job.fast _ _ quick_outer).along id (by circuit)).seq <|
  ((m1op F).along (fun x => ((x.1.1,x.2),x.1.2)) (by circuit)).seq <|
  ((Job.fast _ _ quick_inner).along (fun x => x.1.1) (by circuit)).seq <|
  ((Job.fast _ _ quick_concat).along
    (fun x => (x.1.2.1,single F x.2 x.1.1.1.2)) (by circuit)).seq <|
  ((solve F).along (fun x => slide x.1.1.1.1.1 x.1.1.2.2) (by circuit)).seq <|
  (Job.step (fun x => (x.1.2,x.2)) (by circuit)).seq (Job.fast _ _ quick_concat)

theorem raised_run {y : M1.Report F} (c : (source v).1+1 ≤ n) (r : 2 ≤ n)
    (m : (m1op F).Runs ((v,outer v a),a) y n)
    (z : (solve F).Runs (slide v y.2) C n) (b : C.1+1 ≤ n) :
    (raised F).Runs (v,a) (concat (concat y.1 (single F (inner v a) a)) C) n := by
  let x := ((v,a),outer v a)
  let d := (x,y)
  let e := (d,inner v a)
  let A := concat y.1 (single F (inner v a) a)
  exact ⟨x,⟨rfl,rfl,c⟩,d,⟨rfl,m⟩,e,⟨rfl,rfl,c⟩,(e,A),⟨rfl,rfl,r⟩,((e,A),C),
    ⟨rfl,z⟩,(A,C),⟨rfl,by omega⟩,⟨rfl,b⟩⟩

end NR15.Root.Partition
