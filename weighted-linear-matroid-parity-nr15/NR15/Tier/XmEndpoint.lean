import NR15.Tier.XmEdge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ}
  {Y'' : Type} {u'' : Route F n Y''}

open NR15.Vote
variable {z₁ : Fin n → F} {l' m' : ℕ}

variable {k' t' : ℕ} {cap : ℤ}


structure MeetsEnd (u : Route F n Y) (v : Route F n Y') (color : Fin n → Bool)
    (k l : ℕ) : Prop extends EquivalentAt u v color k l where
  height : ∀ j ∈ u.zone k, u.tall (k+1) j = v.tall (l+1) j

theorem Synchronous.endpoint (a : Synchronous u u' color m m' π init)
    (c : Concise u color m) (e : k < m) (x : i ∈ u.zone k)
    (w : Quiet (u.owner m) π init i) :
    ∃ l < m', MeetsEnd u u' color k l := by
  have g := a.below i w
  have t := Age.last a.old e x
  obtain ⟨l,d,y,z,b⟩ := g _ e _ (t.end_height e) t
  have r : EquivalentAt u u' color k l := ⟨z,b⟩
  have p := r.loose g c e d (a.size i w) y
  refine ⟨l,d,r,?_⟩
  intro j h
  have r₀ := joint_crown a.old (k:=k+1) e (((a.old _ e).join _ _).mpr (.inr ⟨x,h⟩))
  have j' : j ∈ u'.zone l := z ▸ h
  have r₁ := joint_crown a.new (k:=l+1) d (((a.new _ d).join _ _).mpr (.inr ⟨y.live,j'⟩))
  rw [crown,crown,p,a.size i w,a.size j (w.across a.old e x h)] at r₀
  unfold crown at r₁
  omega

theorem EquivalentAt.full (x : EquivalentAt u u' color k l')
    (p : Pattern u m u' m' i color cap)
    (q : RunsTo u color m) (r : RunsTo u' color m')
    (s : Concise u color m) (t : Concise u' color m')
    (d : cap ≤ u.tall m i)
    (e : k < m) (f : l' < m') (a : i ∈ u.zone k)
    (b : u.tall (k+1) i < cap ∨ u'.tall (l'+1) i < cap) :
    u.tall k i = u'.tall l' i ∧ u.tall (k+1) i = u'.tall (l'+1) i := by
  have v : i ∈ u'.zone l' := x.zone ▸ a
  have g := Age.first q e a
  have w := Age.first r f v
  have u₀ := g.stop
  have v₀ := w.stop
  have A : u.tall k i < cap ∧ u'.tall l' i < cap := by
    rcases b with b|b
    · exact ⟨u₀.trans b,(x.right p t e f (u₀.trans b) g).start.trans_lt (u₀.trans b)⟩
    exact ⟨(x.left p s e (v₀.trans b) ((v₀.trans b).trans_le d) w).start.trans_lt
      (v₀.trans b),v₀.trans b⟩
  have l₀ := (x.left p s e A.2 (A.2.trans_le d) w).start
  have l₁ := (x.right p t e f A.1 g).start
  refine ⟨le_antisymm l₀ l₁,le_antisymm ?_ ?_⟩
  · by_contra! y
    have h : u'.tall (l'+1) i < cap := by omega
    exact (lt_irrefl _) (x.right p t e f h ⟨a,by omega,y⟩).stop
  by_contra! y
  have h : u.tall (k+1) i < cap := by omega
  exact (lt_irrefl _) (x.left p s e h (h.trans_le d) ⟨v,by omega,y⟩).stop

end NR15.Radius
