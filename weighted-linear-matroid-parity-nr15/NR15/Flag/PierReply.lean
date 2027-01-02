import NR15.Flag.PierPay
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR15.Flag.Ordered.Bottom.Pass.Pier
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier Course Sight
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {I : Type} {T : I → ℝ}

variable {a : I → Request F} (g : ∀ i, Fits (a i) (T i))
include g

theorem paid_notes : Paid F a (fun i => (reply (a i)).2) T := by
  have b := budget g
  have h := fun i => (g i).width
  have p := paid_dock g
  have k := (p.thenFixed (show Fixed F (fun z : Harbor.Dock F => Summit.read z.1)
    by circuit) b).seq (Vault.paid_deliver (fun i => (g i).cabinet false))
  have v := p.pair k
  have x : Fixed F (fun z : Harbor.File F => z.1.1.2.1) := by circuit
  have r : Fixed F (fun z : Harbor.File F × ℕ => Harbor.line z.1 z.2) := by circuit
  have y : Fixed F (fun z : Harbor.File F × ℕ => Harbor.due z.1 z.2) := by circuit
  exact (v.seq (x.payTab (Fixed.num 0) r _ b h)).pair
    ((v.seq (x.payTab (Fixed.int 0) y _ b h)).pair v.snd.snd.snd)

theorem paid_matrix : Paid F a (fun i => (reply (a i)).1) T := by
  let X := Request F × Vault.Index
  have l : Fixed F (fun z : X => z.1.2.2.2.1) := by circuit
  have m : Fixed F (fun z : X => z.1.2.2.1) := by circuit
  have f : Fixed F (fun z : (X × ℕ) × ℕ => lookup z.1.1.1.1.1 z.1.1.1.2.1.1 z.1.1.1.2.1.2
      z.1.1.2 z.1.1.1.2.2.2.2 z.1.2 z.2) := by
    unfold lookup
    circuit
  exact (Paid.input.pair (paid_index g)).seq (l.payRect m f _ (budget g)
    (fun i => ⟨(g i).height,(g i).width,(g i).area⟩))

theorem paid : Paid F a (reply ∘ a) T :=
  (paid_matrix g).pair (paid_notes g)

end NR15.Flag.Ordered.Bottom.Pass.Pier

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Ordered.Bottom.Pass.Pier
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR53.Phys.Bands NR53.Packing
open NR15.Tier NR15.Run NR15.Tier.Fold
open NR15.Flag.Ordered NR15.Flag.Aux
open scoped Classical
open Sight Course Vault
variable {F : Type} [Field F] [DecidableEq F]
  {N m t : ℕ} {x : Cabinet F} {s : Fin N → ℤ} {i j : Fin N} {a : Fold.Slot x}
  {M : Fold.Panel F} {y : Publication F N (Fin m)} {d : Ledger F N (Fin m)}
  {K : Type} {τ : Reprice.Task K N} {f : Fin m → K} (r : Profile M x τ f)
  {E : (Fin N → F) →ₗ[F] (Fin N → F)} {Q : Mix.Reg F N} {ξ : Mem ℕ}
variable {W : Shelf} (z : Library r.sound y s M W E Q ξ)
    {θ : d.Slot → Fin N} (light : Paint x s)

include r z
theorem capacity (b : Bool) (i : ℕ) (u : i < Vault.cap (led M W b)) :
    Bundle.count (Vault.card (led M W b) i).1 ≤ N := by
  let a : Fold.Slot x := ⟨i,u.trans_eq (cap_card r)⟩
  rw [at_card (a:=a) r]
  split
  next h =>
    obtain ⟨d,θ,n,X,p,_⟩ := z.all a h
    have q := Fintype.card_le_of_injective θ p.pos.inj
    have t : d.n+1 ≤ N := by simpa [Ledger.Slot] using q
    have l := p.stores.len.trans_le ((Nat.le_succ d.n).trans t)
    cases b <;> exact l
  exact Nat.zero_le _

end NR15.Flag.Ordered.Bottom.Pass.Pier
