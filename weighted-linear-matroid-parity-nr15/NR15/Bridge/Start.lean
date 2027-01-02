import NR15.Bridge.View

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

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
variable {pack : Package F} {old newer labels : Mem Bool} {tags : Mem ℕ}
  {cut₀ cap : ℕ} {dep : Depot F} {u : Ordinary.Answer}

theorem all_seen (q : Proper n z) (a : Layout p T n) (old newer : Mem Bool) (w : ℕ) :
    Sees z a old newer w n := by
  intro i _
  let j := a.leg (i,true)
  exact ⟨true,0,currentPin n z j,⟨Nat.zero_le _,q j⟩,by simp,
    (Finset.card_le_univ _).trans (Fintype.card_fin n).le⟩

theorem opened (a : Supports A (markedCost c (chosen p old)) L K T l τ pack α q P B H)
    (t : History τ A L c (chosen p old) K q (mat B) (topForm H B))
    (o : Bands.Ordered n (start (convert pack).1 0))
    (s : ∀ i : Fin n, Pile.Sums i.val ((convert pack).1.2 i.val))
    (obs : Observe K (chosen p old) (chosen p newer)) (U : ℕ) :
    let b := (convert pack).1
    let z := start b 0
    let x := (convert pack).2.1
    ∃ R W, Challenge τ A c L K l (convert pack).2.2 b.1.1.1.1.2 old newer
        (rootsOf r p b (convert pack).2.2 l) U n z x R W ∧
      Exterior (currentPin n z) (evalAt n z.1.1.1.2) R ∧
      History τ A L c (chosen p old) K (evalAt n z.1.1.1.2) W (readable n x) := by
  obtain ⟨_,_,u⟩ := a.full
  have k := u.chart a.marks a.uniform a.listed a.fees a.basis
  obtain ⟨_,_,f,w⟩ := a.restart
  rw [f.filed.length] at w
  have q₁ : Proper n (start (convert pack).1 0) := Proper.known k.stack.root.data
  obtain ⟨R,W,j,y⟩ := from_source f k a.holds a.sync w o s obs (all_seen q₁ _ _ _ U)
  refine ⟨R,W,j,y,?_⟩
  rw [(supported a).1,← same_basis a j]
  exact a.sync.fields.symm ▸ t


end NR15.Bridge
