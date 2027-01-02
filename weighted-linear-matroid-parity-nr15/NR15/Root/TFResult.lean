import NR15.Root.TFAssembly
import NR15.Root.TFTotal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

variable (val : Valid K h f ρ G e χ p x)
    (h₀ : inked K h ρ e χ p x.2.1 L u)

include val
theorem result (tight : bounded K x.2.2.1 d) (small : d ≤ n+2)
    (logs : logFactor (sz+1) ≤ n) (lower : Below F d n) : Result K h f ρ G e χ p x d n := by
  obtain ⟨A,L,a,b,c⟩ := Partition.planned val
  obtain ⟨y,w,v⟩ := assembly (L:=[]) (M:=L) val (vacant_inked val.less)
    tight small logs lower b c b.order (initial_carries ..)
  exact ⟨_,_,_,_,init_plan a,w,v,book χ G small logs⟩

theorem full_result (tight : bounded K x.2.2.1 d) (small : d ≤ n+2)
    (logs : logFactor (sz+1) ≤ n) : Result K h f ρ G e χ p x d n := by
  induction d generalizing I x with
  | zero =>
    exact result val tight small logs fun _ _ p _ => False.elim (Nat.lt_irrefl _ p)
  | succ d ih =>
    apply result val tight small logs
    intro U f₀ g₀ B k f ρ G e χ p x' s t _ z
    exact ih s t (by omega) z

omit val
def fuel (n : ℕ) := (2 * 2^30)*(n+3)^8

theorem fuel_ok (χ : I → Bool) (G : Finset I) : fee G χ sz ≤ fuel sz := by
  have a : darkQuota χ G + 1 ≤ sz+3 := by
    have t := card_le_univ (dark χ univ)
    unfold darkQuota
    omega
  have z : Loom.quota G + 1 ≤ sz+3 := by unfold Loom.quota; omega
  have p : (dark χ univ).card+1 ≤ sz+3 := by have u := card_le_univ (dark χ univ); omega
  have u : mass G χ ≤ (sz+3)*(sz+3)+(sz+3)*(sz+3) :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) a) (Nat.mul_le_mul z p)
  have t : logFactor (sz+1) ≤ sz+3 := Nat.log_le_self ..
  unfold fee scale fuel
  refine le_trans (Nat.mul_le_mul u (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t 6))) ?_
  exact le_of_eq (by ring)

def serviceJob (F : Type) [Field F] [DecidableEq F] : Job F (Request F) (Package F) :=
  ((init F).along id (by circuit)).seq <|
    (Job.step (fun x => (x.2,fuel (source x.1.1.1.1).1)) (by
      simp only [fuel,pow_succ,pow_zero]
      circuit)).seq (machine F).execute

end NR15.Root.TF
