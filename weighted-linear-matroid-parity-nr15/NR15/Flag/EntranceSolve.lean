import NR15.Flag.EntranceCost

/-! Invoke the saturated solver and certify the size, occurrence,
language and witness address of its returned block. -/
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
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)


variable {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N}
    (printed : ∀ a', Fold.Child r.sound a a' →
      Printed x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a') (ξ a') (γ a'))

variable (link : ∀ l, Matches r.sound a ξ γ l (C l) (θ₀ l)
      (fromBook (M,a.val) U₀ (name l)))
    (past : Frontier r.sound a ξ ψ)

variable {Y : ProbeData F}
    (probes : Probed r.sound a n ξ γ ψ M Y)
    (chosen : select (M,a.val) = name b)
local notation "G₁" => requestAt (D₁) Y Z

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
local notation "A₀" => TF.heavyArms C b

include r c light mounted best link past probes chosen ok
theorem solution :
    ∃ (B : Bundle.Block F) (d : Ledger F N (Fin m)) (t : ℝ),
      Deck.Solve J (G₁) B t ∧ t ≤ price r.sound a ∧
      AtCell x y s (Fold.bot a) (Fold.hub r.sound a) d ∧
      TF.Receipt C q (number (D₁) θ₀) (A₀) (stand (D₁) (name b))
        B (n+N) (NR15.Root.TF.scale N) (amount r a z k W) Fin.val d ∧
      TagTree.Agrees Z B.2.2 (n+N) ∧ d.n+1 = #(Fold.Core r.sound a) := by
  have h := docked r light c mounted best link past probes chosen
  have children (i) := (mounted i).valid
  have width := width_eq r light c mounted
  have big : 2 ≤ Fintype.card (TF.Cells C) - 1 := by
    rw [width];have := enough_arms r.sound a;omega
  have nz := nontiny r c children b
  haveI : Nonempty (TF.Wing C b) := ⟨⟨some ⟨0,nz⟩,Option.some_ne_none _⟩⟩
  obtain ⟨j,v,m⟩ := best.1
  obtain ⟨B,d,t,l,w,p⟩ :=
    h.solve c.u.data c.u.active c.u.calendar c.u.safe c.live
      (fun i => (read r c children i).1) (fun i => (read r c children i).2)
      light.binary v m ok big (width.trans_le (full_count ..))
  have limit : Deck.limit (G₁) = n+N := congrArg (n+·) (order_eq r)
  have ch : (Deck.chosen (G₁)).2 = stand (D₁) (name b) := by
    change (Deck.row (rows (D₁)) (select (b₁))).2 = _
    rw [chosen,row_at r c]
    rfl
  rw [limit,ch] at l
  rw [limit] at w
  refine ⟨B,d,_,t,Nat.cast_le.mpr (price_le r light c mounted best),?_,l,w,p.trans width⟩
  rw [← c.here]
  exact Calendar.post r.sound.own r.sums c.u.slice c.u.now
    (Calendar.panel c.u.data c.u.active z c.u.calendar) c.room.le l.seen l.rank

end Bottom
end NR15.Flag.Ordered
