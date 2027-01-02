import NR15.Flag.ArchiveAdd
import NR15.Flag.SummitLog
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace Parameters

def Poly (c : ℕ) (f : Size → ℕ) :=
  ∃ A l : ℕ, ∀ p, Sized c p → f p ≤ A * (logFactor (total p))^l

namespace Poly

variable {f g : Size → ℕ}

theorem mono {A B j l x : ℕ} (a : A ≤ B) (h : j ≤ l) :
    A * logFactor x^j ≤ B * logFactor x^l :=
  Nat.mul_le_mul a (Nat.pow_le_pow_right (logFactor_pos x) h)

theorem via (h : Poly c f) (a : ∀ p, Sized c p → g p ≤ f p) : Poly c g := by
  obtain ⟨A,l,h⟩ := h
  exact ⟨A,l,fun p u => (a p u).trans (h p u)⟩

theorem bound (h : Poly c f) : ∃ j, ∀ k, j ≤ k → ∀ p, Sized c p → f p ≤ factor k (total p) := by
  obtain ⟨A,l,h⟩ := h
  exact ⟨A+l,fun k m p u => (h p u).trans (mono (by omega) (by omega))⟩

theorem const (n : ℕ) : Poly c (fun _ => n) := ⟨n,0,fun _ _ => by simp⟩
theorem logs : Poly c (fun p => logFactor (total p)) := ⟨1,1,fun _ _ => by simp⟩
theorem logs_of (h : Poly c f) (r : ∀ p, Sized c p → g p ≤ f p*total p) :
    Poly c (fun p => logFactor (g p)) := by
  obtain ⟨A,l,b⟩ := h
  refine ⟨A+2+l+2,1,fun p u => ?_⟩
  rw [pow_one]
  simpa using Bottom.Pass.Summit.Size.log_growth (p:=total p) (r:=0)
    (C:=A) (d:=l) ((r p u).trans (Nat.mul_le_mul_right _ (b p u)))

theorem mul (h : Poly c f) (r : Poly c g) : Poly c (fun p => f p * g p) := by
  obtain ⟨A,l,b⟩ := h
  obtain ⟨B,m,r⟩ := r
  refine ⟨A*B,l+m,fun p u => (Nat.mul_le_mul (b p u) (r p u)).trans_eq ?_⟩
  rw [pow_add]; ring
theorem add (h : Poly c f) (r : Poly c g) : Poly c (fun p => f p + g p) := by
  obtain ⟨A,l,b⟩ := h
  obtain ⟨B,m,r⟩ := r
  refine ⟨A+B,l+m,fun p u => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add ((b p u).trans (mono le_rfl (by omega))) ((r p u).trans (mono le_rfl (by omega)))
theorem pow (h : Poly c f) (k : ℕ) : Poly c (fun p => f p ^ k) := by
  obtain ⟨A,l,b⟩ := h
  refine ⟨A^k,l*k,fun p u => (Nat.pow_le_pow_left (b p u) k).trans_eq ?_⟩
  rw [mul_pow,pow_mul]

theorem norm : Poly c (fun p => factor c (total p)) :=
  (const _).mul (logs.pow _)
theorem high : Poly c (height c) := norm.add (const _)
theorem call : Poly c work :=
  ((const _).mul (((const 2).logs_of (g:=fun p => total p+1)
    fun _ v => by have := v.pos; omega).pow 6)).add (const _)
theorem wide : Poly c (spread c) := by
  have fuel : Poly c (fun p => Flock.fuel (total p) (work p)) :=
    ((((const _).mul call).add (const _)).mul (((const _).mul logs).add (const _))).add (const _)
  exact ((((fuel.add ((const _).mul call)).add (const _)).add (const _)).add
    ((const _).mul high))

theorem deep : Poly c (large c) :=
  ((wide.logs_of (fun _ _ => le_rfl)).add (const _)).add logs

theorem scaled : Poly c (fun p => Credit.scale (spread c p) (c+1)) :=
  (((const _).mul wide).mul wide).mul
    ((((const _).mul wide).mul (const _)).add (const _))

theorem top : Poly c (fun p => logFactor (spread c p * radius p)) := by
  apply (wide.mul (const (c+1))).logs_of
  intro p v
  have h : radius p ≤ (c+1)*total p :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (v.charge.trans (Nat.mul_le_mul_left _ v.rows))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

end Poly

end Parameters
end NR15.Flag.Aux.Epoch
