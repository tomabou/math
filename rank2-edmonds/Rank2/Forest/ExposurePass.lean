import Rank2.Forest.ExposureProgram

/-! Traversing a finite family of windows. The dense
two-site pass fits into one quadratic budget, while the
sparse pass is used on both sides of every motion. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}
open Polynomial
variable {A B : Request m} {P Q : Claim m} {f : Gear d m k} {l : ℕ}

variable {I : Type}

def withAll (A : Request m) (T : Finset I) (τ : I → Fin 6 → Fin m) : Request m :=
  fun K _ M => A K M ∧ ∀ p ∈ T, Tiny (window M (τ p))

def withLocal (A : Request m) : Request m :=
  fun K _ M => A K M ∧ Local M.lhs M.mid M.rhs (Support.all m)

theorem checkAll (T : Finset I) (τ : I → Fin 6 → Fin m)
    (hk : Solves f i w (withAll A T τ)) : Solves f i (T.card*testFee k+w) A := by
  induction T using Finset.induction_on generalizing A with
  | empty =>
    rw [Finset.card_empty,zero_mul,zero_add]
    exact hk.infer (fun h => ⟨h,by simp⟩)
  | @insert j T hj ih =>
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul,add_comm _ (testFee k),add_assoc]
    apply check (τ j)
    apply ih
    apply hk.infer
    intro K _ M h
    refine ⟨h.1.1,?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with e|e
    · subst p; exact h.1.2
    exact h.2 _ e

def pairWindow (p : PairAt m) := Trio p.1 p.2 p.2

omit [DecidableEq K] in
theorem getLocal (h : ∀ p : PairAt m, Tiny (window M (pairWindow p))) :
    Local M.lhs M.mid M.rhs (Support.all m) := by
  constructor
  · intro i _
    have hl := Vanishes.local_conditions (h (i,i))
    exact (Bundle.sub_single (pairWindow (i,i)) 0).mp (hl.single 0 rfl)
  intro i j _ _ _
  have hl := Vanishes.local_conditions (h (i,j))
  exact (Bundle.sub_pair (pairWindow (i,j)) 0 1).mp (hl.two (i := 0) (j := 1) rfl rfl)

theorem densePass (hk : Solves f i w (withLocal A)) :
    Solves f i (m*m*testFee k+w) A := by
  have h : (Finset.univ : Finset (PairAt m)).card = m*m := by simp [PairAt]
  rw [←h]
  apply checkAll _ pairWindow
  exact hk.infer (fun e => ⟨e.1,getLocal (fun j => e.2 j (Finset.mem_univ _))⟩)

def signed (A : Request m) (T : Finset I) (τ : I → Tag m) (v : I → Bool) : Request m :=
  withClaim A (answers T τ v)

theorem allBits (T : Finset I) (τ : I → Tag m)
    (hk : ∀ v : I → Bool, Solves f i w (signed A T τ v)) :
    Solves f i (T.card*askFee k+w) A := by
  induction T using Finset.induction_on generalizing A with
  | empty =>
    rw [Finset.card_empty,zero_mul,zero_add]
    exact (hk (fun _ => false)).infer (fun h => ⟨h,fun _ e => (Finset.notMem_empty _ e).elim⟩)
  | @insert j T hj ih =>
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul,add_comm _ (askFee k),add_assoc]
    apply ask (τ j)
    intro b
    apply ih
    intro v
    apply (hk (Function.update v j b)).infer
    intro K _ M h
    refine ⟨h.1.1,?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with e|e
    · subst p; rw [Function.update_self]; exact h.1.2
    rw [Function.update_of_ne (show p ≠ j by rintro rfl; exact hj e)]
    exact h.2 _ e

end Rank2.Expose.Device

