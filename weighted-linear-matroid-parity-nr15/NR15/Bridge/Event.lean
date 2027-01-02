import NR15.Bridge.Start
import NR15.Bridge.Fresh
import NR53.PrefixRounds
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

structure Event (τ : Reprice.Task (Ordinary.Name p T) n)
    (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h) (K : Selection p)
    (u : Ordinary.Answer) (old newer : Mem Bool) (U : ℕ) (y : Surface F)
    (R : Matrix (Fin n) (Fin n) F) (W : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  job : Challenge τ A c L K u y.2.2 y.1.1.1.1.1.2 old newer
    (rootsOf r p y.1 y.2.2 u) U n (start y.1 0) y.2.1 R W
  outside : Exterior (currentPin n (start y.1 0)) (nowPrice n y.1) R
  history : History τ A L c (chosen p old) K (nowPrice n y.1) W (readable n y.2.1)
  filed : ∃ C π, Branched.Filed τ C π y.1
  colors : Restart.Colors τ y.2.1
  size : y.1.1.1.1.1.1 = n

theorem relevant (a : Relevant A L c (chosen p old) K T u pack)
    (hn : NeZero (convert pack).1.1.1.1.1.1)
    (o : anchored (convert pack).1)
    (obs : Observe K (chosen p old) (chosen p newer)) (U : ℕ) :
    let n := (convert pack).1.1.1.1.1.1
    letI := hn
    ∃ (τ : Reprice.Task (Ordinary.Name p T) n), ∃ R W,
      Event τ A c L K u old newer U (convert pack) R W := by
  obtain ⟨n,τ,α,q,Q,B,H,b,h⟩ := a
  obtain ⟨rd,lt,j,_⟩ := b.restart
  have e := j.filed.length
  subst n
  obtain ⟨R,W,m,n,t⟩ := opened b h o (fun i => Rounds.summed_after pack _ i.isLt) obs U
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := rd
  have e := k.length
  subst N
  exact ⟨τ,R,W,m,n,t,⟨_,_,j.filed⟩,Restart.colors k j.filed lt b.sync,rfl⟩


end NR15.Bridge
