import NR15.Flag.WarmLegs
import NR15.Flag.WarmWharf
import NR15.Flag.WarmWage
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Wharf
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open NR15.Tier NR15.Flag.Aux.Ridge Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m : ℕ} {x y : Cabinet F} {q : Fold.Slot x} {r : Fold.Slot y}
    {M M' : Fold.Panel F} {N N' : ℕ} {H H' : Mem Card} {w w' : Route}
    {σ : Fin n → Fin m} {i j : Fin n} {l : Log} {hits : Set (Fin n)}
    (p : Level.Sound n x) (p' : Level.Sound m y)
    (g : Growing n x 0) (b : Retained x y l σ hits)
    (v : Lift p p' l σ q r)
    (a : Legs x l σ M M' w.1 w'.1)
local notation "place₀" => (Prod.mk M (Fin.val q))
local notation "place₁" => (Prod.mk M' (Fin.val r))
local notation "boat₀" => (((place₀,N,H),w) : Wharf.Form F)
local notation "boat₁" => (((place₁,N',H'),w') : Wharf.Form F)

/-- For a direct lower slot both the prior arm names and the rest of
the packet are exactly those of the archived child. -/
theorem slotted {u : Fold.Slot x} {u' : Fold.Slot y}
    (e : lowerAt place₀ i.val = u.val+1) (e' : lowerAt place₁ (σ i).val = u'.val+1)
    (t : (H' u'.val).1 = (H u.val).1) :
    PriorMatch boat₀ boat₁ i.val (σ i).val := by
  have h : Bottom.prior boat₁.1 (σ i).val = Bottom.prior boat₀.1 i.val := by
    simp only [prior,cardAt,fromBook,e,e',Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,t]
  exact ⟨congrArg Bundle.count h,congrArg Prod.snd h,by
    funext j
    simp only [live,e,e',Nat.succ_ne_zero,if_false,h]⟩

include p p' g b v a in
theorem unlisted
    (same : Fold.Panel.cabinet M = Uncut.thin x)
    (same' : Fold.Panel.cabinet M' = Uncut.thin y)
    (d : depth place₀ = Fold.bot q) (d' : depth place₁ = Fold.bot r)
    (h : i ∈ Fold.Core p q) (t : j ∈ Fold.Core p q)
    (peer : Fold.Panel.peer M i.val = j.val)
    (e : lowerAt place₀ i.val = 0) (e' : lowerAt place₁ (σ i).val = 0) :
    PriorMatch boat₀ boat₁ i.val (σ i).val := by
  have h₀ := v.survives p p' g b (Fold.shrink p q h)
  have t₀ := v.survives p p' g b (Fold.shrink p q t)
  have wage : Slice.wage x (Fold.bot q+1) j.val = Slice.wage y (Fold.bot r+1) (σ j).val :=
    (v.ends p p' g b).rate _ t
  have s := a.serial i h₀
  have m := a.peer i j h₀ t₀ peer
  have ℓ := a.raw _ t₀
  have c := b.color _ t₀
  constructor
  · simp only [sizeOfCard,prior,cardAt,fromBook,e,e',ite_true];rfl
  · simp only [prior,cardAt,fromBook,e,e',ite_true,tiny,s,peer,m,same,same',d,d',
      Fold.thin_count,Fold.thin_wage,newborn,wage,c]
  funext k
  simp only [live,e,e',ite_true,cardAt,fromBook,tiny,peer,m,newborn,ℓ]

end NR15.Flag.Aux.Wharf
