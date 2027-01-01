import FastLDMI.Audit.Sites.Build
import FastLDMI.Execution.Install

/-!
The installer's engine and membership table consume the same site
descriptor. No axis is accepted by the concrete loop. The output headers
still point to the descriptor's lists, also in multi-site executions.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}


open FastLDMI.Blocking FastLDMI.Blocking.Tree FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Numeric Numeric.Power
open Control
open MM.Schur (Sq)
noncomputable section

variable [DecidableEq K] {N b c t : ℕ} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {S : Finset (Fin N)} {L : List (Label (Fin N) K)}
  {ll : List (Tree.Group N K)} {z z' : Physical N K} {xs : List (Header N K)}

def Label.ref (a : Label (Fin N) K) : SiteRef N K := ⟨a.site,a.rows⟩

inductive PutRows (g : Fin N → Fin N) (B : Sq K N) (k : ℕ) :
    List (Label (Fin N) K) → ℕ → Physical N K → List (Header N K) → ℕ → Physical N K → ℕ → Prop
  | nil {b z} : PutRows g B k [] b z [] b z nullWork
  | cons {a b t x z₀ z₁ as₀ xs c z₂ m f} {e : TF.Engine (Fin N) K} :
      BuildRows TF.standardOrder g B k a e t →
      enter a.ref b e z₀ = ⟨(x,z₁),f⟩ →
      PutRows g B k as₀ x.view.bound z₁ xs c z₂ m →
      PutRows g B k (a::as₀) b z₀ (x::xs) c z₂ (installFee t f+m)

theorem PutRows.retain (v : PutRows g B k L b z xs c z' m) :
    xs.map Header.data = L.map Label.ref := by
  induction v with
  | nil => rfl
  | cons _ e _ ih =>
    have h := (Prod.mk.inj (congrArg MM.Result.value e)).1
    rw [List.map_cons,List.map_cons,ih]
    exact congrArg (· :: _) (congrArg Header.data h.symm)

theorem put_iff (bound : N ≤ 2^k) (valid : ∀ a ∈ L, InFrame axis g B a) :
    Put axis g B k (L.map Label.ref) b z xs c z' m ↔ PutRows g B k L b z xs c z' m := by
  induction L generalizing b z xs c z' m with
  | nil =>
    constructor
    · intro q; cases q; exact .nil
    · intro q; cases q; exact .nil
  | cons a L ih =>
    obtain ⟨p,w⟩ := List.forall_mem_cons.mp valid
    have u : Fintype.card (Fin N) ≤ 2^k := by simpa using bound
    constructor
    · intro q
      cases q with
      | cons t f r => exact .cons ((build_iff u p).mp t) f ((ih w).mp r)
    · intro q
      cases q with
      | cons t f r => exact .cons ((build_iff u p).mpr t) f ((ih w).mpr r)

theorem install_iff (bound : N ≤ 2^k) (valid : ∀ a ∈ L, InFrame axis g B a) :
    Install axis g B k (project L) b z ll c z' m ↔
      ∃ xs, PutRows g B k L b z xs c z' m ∧ xs.map Header.view = ll ∧
        ∀ x ∈ xs, Header.Valid x axis := by
  have u : ∀ a ∈ L.map Label.ref, SiteRef.Valid a axis := by
    intro a e
    obtain ⟨A,q,rfl⟩ := List.mem_map.mp e
    exact (valid _ q).ordered
  have h : (L.map Label.ref).map SiteRef.site = project L := by
    rw [List.map_map]; rfl
  rw [← h,install_exact u]
  apply exists_congr
  intro xs
  rw [put_iff bound valid]

end
end FastLDMI.Audit.Sites
