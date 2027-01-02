import NR15.Flag.FoamOpen
import NR15.Flag.FoamPay
import NR15.Flag.FoamArmsPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Foam
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Root.DNS Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {ξ : Mem ℕ}
    {D : Finset (Fin N)} {A : Ids} {d : Bool}
    {ι : Type} {T : ι → ℝ}

open Bottom
abbrev Request (F : Type) := Wharf.Form F × Mem ℕ × ℕ
def packet (w : Request F) :=
  Foam.seats w.2.1 w.2.2 (outRows w.1.1.1 (Wharf.center w.1.2))
def projected (w : Request F) :=
  pending w.1 w.2.1 w.2.2

variable {u : ι → Request F}
    (g : Budget T)
    (h₀ : ∀ i, ((Fold.core (lists (u i).1.1.1)).1:ℝ) ≤ T i)
    (v₀ : ∀ i, (Foam.amount (u i).1:ℝ) ≤ T i)

include g h₀
theorem packet_paid :
    Paid F u (packet ∘ u) T := by
  let f (w : Request F) := Fold.core (lists w.1.1.1)
  let p (w : Request F × ℕ) := decide (owner w.1.1.1.1 w.2 ≠ Wharf.center w.1.1.2)
  let a (w : Request F) := pick (fun j => p (w,j)) (f w)
  have b := Fixed.var (F:=F) (X:=Request F)
  have y : Paid F u (a ∘ u) T :=
    paid_pick (F:=F) (a:=f) (P:=p) g h₀ (by unfold f;circuit) (by unfold p;circuit)
  have z := y.pair (b.snd.paid u g)
  exact z.seq (paid_seats (F:=F) (u:=fun i => (a (u i),(u i).2))
    (a:=Prod.fst) (r:=fun w => w.2.2) (ξ:=fun w => w.2.1)
    g (fun i => (Nat.cast_le.mpr (pick_len (fun j => p (u i,j)) (f (u i)))).trans (h₀ i))
    Fixed.var.fst Fixed.var.snd.snd Fixed.var.snd.fst)

include v₀
theorem projected_paid : Paid F u (projected ∘ u) T := by
  have h := (Fixed.var.fst.paid u g).seq (paid_side g v₀)
  refine ((packet_paid g h₀).pair h).seq (Mix.union_paid g ?_ ?_)
  · intro i c
    exact (Nat.cast_le.mpr ((Foam.size _ _ c _).trans (pick_len _ _))).trans (h₀ i)
  intro i c
  have t : (Mix.get (side (u i).1) c).1 ≤ (members (u i).1).1 := by
    let D := members (u i).1
    have m : Tile.names (Mix.get (side (u i).1) c) ⊆ (Tile.names D).image (fun y => y/2) := by
      intro j e
      obtain ⟨k,b,_,rfl⟩ := Mix.classify_member.mp e
      exact mem_image.mpr ⟨k,b,rfl⟩
    have k : Mix.simple (Mix.get (side (u i).1) c) := Mix.classify_orderly _
    rw [← k.card]
    exact (card_le_card m).trans (card_image_le.trans (card_image_le.trans_eq (card_range _)))
  exact (Nat.cast_le.mpr (t.trans (by rw [amount_eq];omega))).trans (v₀ i)
end NR15.Flag.Aux.Foam
