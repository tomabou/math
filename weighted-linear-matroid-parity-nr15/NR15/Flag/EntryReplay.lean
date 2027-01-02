import NR15.Flag.ScriptOne
import NR15.Flag.EntryPoint
import NR15.Flag.PaleSlipFinal

/-! Although the numerical arms may be almost all white, a
single replay of the pale probes touches only dark names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (limit r.sound a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k (limit r.sound) l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


variable {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N}
    (printed : ∀ a', Fold.Child r.sound a a' →
      Printed x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (limit r.sound a') (ξ a') (γ a'))

variable (link : ∀ l, Matches r.sound a ξ γ l (C l) (θ₀ l)
      (fromBook (M,a.val) U₀ (name l)))
    (past : Frontier r.sound a ξ ψ)

variable {Y : ProbeData F}
    (probes : Probed r.sound a n ξ γ ψ M Y)
    (chosen : select (M,a.val) = name b)
local notation "G₁" => requestAt (D₁) Y Z

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    {B : Bundle.Block F}

variable {I : Ids} {P₀ : Bundle.Packet}
    (hit : Delivered b₀ a y s n U₀ Z ξ γ ψ B d P₀)
    {Y₀ : Grid F}
open Pale

theorem pool_dark {V : Bundle.Packet} (st : Bundle.Stores d V) :
    #(Bundle.pool V true) ≤ #(Counter.visible d) := by
  apply le_trans _ (card_image_le (f:=Counter.addr (V,0)))
  apply card_le_card
  intro i p
  obtain ⟨j,e,w,rfl⟩ := Bundle.mem_pool.mp p
  rw [st.len] at e
  have m : Bundle.black V j = true := w.resolve_left (by decide)
  let a : Fin d.n := ⟨j,e⟩
  have h : Counter.enabled d (some a) := .inr ((st.color _).trans (by rw [show a.val = j from rfl,m];rfl))
  refine mem_image.mpr ⟨_,Counter.accept _ h,?_⟩
  simp [Counter.addr,place,a,st.len,Nat.sub_sub_self e.le,Nat.ne_of_gt (Nat.sub_pos_of_lt e)]

def dark_limit (N R : ℕ) := (R+2)*(NR15.Root.TF.scale N+6)
def dark_test (B : Bundle.Block F) (I : Ids) (Y₀ : Grid F) :=
  Script.single (Bundle.active B true) (3*I.1) Y₀

include hit light in
theorem Delivered.short :
    Script.Compact (dark_test B I Y₀).1 (dark_limit N (Level.count x)) := by
  have z := hit.flow true
  have c := hit.charged true
  have b : spending b₀ a true ≤ dark_limit N (Level.count x) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (card_black _ _) 2)
  refine Script.compact_one z.listed (fun i m => (z.after _ m).1) ?_ (c.changes.trans b)
    (c.effort.trans (Nat.cast_le.mpr b))
  refine (pool_dark hit.seen.toStores).trans ((hit.cell.active light.white
    (S:=Fold.Core b₀ a) (fun _ u => Fold.in_core.mpr u)).trans ?_)
  have p := card_black x (Fold.Core b₀ a)
  unfold dark_limit
  exact le_trans (Nat.add_le_add p (show 1 ≤ 2 from by decide))
    (Nat.le_mul_of_pos_right _ (by omega))

end Bottom
end NR15.Flag.Ordered
