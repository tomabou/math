import NR15.Wall.State
import NR15.Bridge.Restricted
import NR15.Wall.Linked
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Wall

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}
open NR53.Repair NR53.Repair.Actual.Forest
variable {G : Matrix (Fin n) (Fin n) F}
open NR53.Repair.Actual NR53.Phys NR53.Wedge.Spin.Crop
variable {m : ℕ} {e : Fin n ↪ Fin m} {a₀ : Layout p S m} {a₁ : Layout p T n}
  {α₀ : Spin.Structure (Fin m)} {π₀ ρ₀ q₀ s₀ : Fin m → ℤ}
  {B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M₀ N₀ : Matrix (Fin m) (Fin m) F} {H₀ : Form F (Fin m → F)}
  {Z₀ : List (Fin m)} {P₀ : FamilyOut F (Fin m)} {b₀ : Bool}
  {D : Matrix (Fin n) (Fin n) F}
  {W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {φ : (Fin n → F) →ₗ[F] (Fin m → F)}
variable {τ ν : Reprice.Task (Ordinary.Name p T) n}
  {v : Addr} {l : Ordinary.Answer} {d k : ℕ} {x : Tableau F}
  {z : Front.Cabinet F} {q' : Fin n → ℤ}
  {B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open NR53.Branched.Restart
open scoped Classical
open NR53.Front NR53.Repair.Actual.Middle
variable {R : Matrix (Fin n) (Fin n) F}
  {W' : (Fin n → F) →ₗ[F] (Fin n → F)}
open NR53.Branched.Refill NR53.Phys.Reader NR53.Phase NR53.Substitute.Pool
variable [NeZero n]

open NR15.Bridge
variable {u : Bank.Old F n} {p₁ : Meter.Source F n} {f : Mem Chain.Strip}
  {t h₁ : ℕ} {aᵣ : Fin n → Fin n} {H' : Form F (Fin n → F)}
  {κ' : Replace.Packet F}

def Arrival (τ : Reprice.Task (Ordinary.Name p T) n)
    (A : Mat F r p) (L : Prices r h) (c : Fin p → ℤ) (J K : Selection p)
    (aᵣ : Fin n → Fin n) (q' : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) (C : Matrix (Fin n) (Fin n) F) :=
  ∃ (S : Selection r) (m : ℕ) (a₀ : Layout p S m) (e : Fin n ↪ Fin m)
    (M₀ N₀ : Matrix (Fin m) (Fin m) F) (α₀ : Spin.Structure (Fin m))
    (π₀ q₀ s₀ : Fin m → ℤ) (P₀ : FamilyOut F (Fin m))
    (B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))
    (H₀ : Form F (Fin m → F))
    (D₀ : Matrix (Fin n) (Fin n) F) (H' : Form F (Fin n → F))
    (W : (Fin n → F) →ₗ[F] (Fin n → F)),
    Labels.Exchange A L c a₀ J K T M₀ N₀ ∧
    (∀ i, e ((Branched.layout τ).leg i) = a₀.leg i) ∧
    Built true α₀ π₀ q₀ s₀ P₀ B₀ ∧
    Spin.physical (forestForm H₀ B₀) = N₀ ∧ Height.Away α₀ (a₀.cuts T) ∧
    weight q₀ (a₀.cuts T) = 2*NR53.cost L.price (S \ T) ∧
    (mat B₀).comp (usable F τ e) = (usable F τ e).comp W ∧
    C = Spin.physical ((forestForm H₀ B₀).pull (usable F τ e)) ∧
    Pulls D₀ M W ∧ Uncut.change R M = C ∧
    Spin.physical H' = outside aᵣ R ∧
    Parity.Respond H₀ (a₀.cuts T) q₀ H' ((usable F τ e).comp (colsMap D₀)) q' aᵣ

theorem arrive (a : Bridge.History τ A L c J K (evalAt n p₁.start.1.1.1.2) W p₁.table)
    (b : Exterior (currentPin n p₁.start) (evalAt n p₁.start.1.1.1.2) R)
    (z : Roots p₁.root (currentPin n p₁.start) p₁.color (evalAt n p₁.start.1.1.1.2)
      (piles n p₁.start) R W)
    (w : Uncut.change R W = p₁.table)
    (v : Descent.Route p₁ f h₁ (Descent.initial p₁ R) u k t) :
    ∃ Y, Roots p₁.root u.owner p₁.color u.price u.pile u.matrix Y ∧
      Uncut.change u.matrix Y = p₁.table ∧
      Arrival τ A L c J K u.owner u.price u.matrix Y p₁.table := by
  obtain ⟨S,m,a₀,e,M₀,N₀,α₀,π₀,q₀,s₀,P₀,B₀,H₀,g,j,b₀,q,y,l,h,i,o,a₁⟩ := a
  have x : Safe p₁ (usable F τ e) W H₀ q₀ (a₀.cuts T) (Descent.initial p₁ R) := by
    have r : Repair.Carries (maskFee τ (q₀ ∘ e)) (evalAt n p₁.start.1.1.1.2)
        (1 : Matrix (Fin n) (Fin n) F) := by rw [o];exact Repair.Carries.ident
    exact Wall.start (X:=p₁) (u:=Descent.initial p₁ R) (W:=W) z w b l
      (usable_narrow (τ:=τ) (e:=e) (q₀:=q₀) r)
  obtain ⟨D,M,H,c₀,r₀,t₀,f₀,v₀⟩ := route v x
  exact ⟨M,c₀,r₀,S,m,a₀,e,M₀,N₀,α₀,π₀,q₀,s₀,P₀,B₀,H₀,D,H,W,
    g,j,b₀,q,y,h,i,a₁,t₀,r₀,f₀,v₀⟩



theorem Arrival.limited (a : Arrival τ A L c J K (currentPin n z)
    (evalAt n z.1.1.1.2) R W C)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) R W)
    (t : Separate (realm τ) (currentPin n z) (piles n z))
    (w : Linked z R W x α q B G D κ' H)
    (e : Branched.Aligned (Branched.layout τ) α)
    (h : BasisMove (Branched.layout τ) G)
    (v₁ : Holds A (markedCost c K) L K T (Branched.layout τ) d v l x)
    (r₁ : Rates (Branched.layout τ) K (markedCost c J) L ρ) :
    ∃ X, X.Perm ((Branched.layout τ).order (J ∆ K)) ∧
      Height.Limited (orderTag n κ') α X (56*((J ∆ K).card:ℤ)+8) := by
  obtain ⟨_,_,_,e₀,_,_,_,_,_,_,_,_,_,D₀,H₁,W₀,g,j,b₀,q,y,h₀,i,o,pl,k₀,f₀,r₀⟩ := a
  obtain ⟨b,k⟩ := Wall.together w pl k₀
  rw [o] at k
  obtain ⟨_,s⟩ := w.kept
  exact Bridge.restricted g ⟨usable_lifts F τ e₀,h,line i b,k⟩ j b₀ q y h₀
    e s w.size (sign_odd _) w.blank w.sub (Wall.terminal w e.zone u t f₀ r₀) (Wall.base v₁ w) r₁ v₁.cost

end NR15.Wall
