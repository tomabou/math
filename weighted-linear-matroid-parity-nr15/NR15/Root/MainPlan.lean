import NR15.Root.HeavyList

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

def plan (F : Type) [Field F] [DecidableEq F] : Job F (TF.Request F) (Inventory F) :=
  Job.toggle (fun x => x.2.2.1) (by circuit)
    ((Job.step (fun x => (x.1.1.1,x.2.2.2)) (by circuit)).seq (raised F))
    ((Job.step (fun x => x.1.1.1) (by circuit)).seq (solve F))

def cutoff (n : ℕ) (G : Finset I) (d : Bool) :=
  if d then Loom.quota G else n / 2

theorem planned (val : TF.Valid K h f ρ G e χ p x) :
    ∃ A L, (plan F).Runs x A (due χ G) ∧
      Listed K h e χ p (cutoff sz G x.2.2.1) univ L ∅ A ∧
      Seat.Ready e f L G x.2.2.1 x.2.2.2 := by
  have d := val.heavy
  unfold TF.special at d
  split at d
  next t =>
    obtain ⟨i,r,u,g,w⟩ := d
    obtain ⟨L,A,a,z,q⟩ := via_heavy val.stored val.stars val.grade val.priced g
    refine ⟨A,L,Job.branch_true t ⟨(x.1.1.1,e i),⟨?_,(raised F).pos a⟩,a⟩,?_,?_⟩
    · rw [r]
    · rw [cutoff,ite_eq_left t]; exact z
    rw [Seat.Ready,ite_eq_left t]
    exact ⟨i,r.symm,u,q,w⟩
  next t =>
    obtain ⟨A,L,a,z⟩ := produced val.stored val.stars val.grade val.priced
    have o : sz ≤ Loom.quota G := by rw [d,Loom.quota,card_empty,Nat.sub_zero]
    have e := charge_smaller χ G o (le_refl (R χ))
    refine ⟨A,L,Job.branch_false (Bool.eq_false_iff.mpr t)
      ⟨x.1.1.1,⟨rfl,((solve F).pos a).trans_le e⟩,(solve F).mono a e⟩,?_,?_⟩
    · rw [cutoff,ite_eq_right t]; exact z
    rwa [Seat.Ready,ite_eq_right t]

end NR15.Root.Partition
