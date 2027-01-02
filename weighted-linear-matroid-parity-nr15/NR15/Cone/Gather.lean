import NR15.Cone.Bring
import NR15.Regrade.Lift
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


open NR53.Repair.Actual.Middle
variable [NeZero n] [NeZero m] {a₁ : Layout p T m}
  {C U : Matrix (Fin n) (Fin n) F}
  {V : Matrix (Fin m) (Fin m) F} {R₁ : Grid F × Grid F}

theorem read (a₀ : Rebuilt A w L K T u pack) (h : pack.1.width = m)
    (z : Middle.Proper m (Branched.start (convert pack).1 0))
    (b : Pine.Condition m pack.1 φ) (d₁ : Pine.Separate m pack.1.tape φ)
    (v₀ : Handoff.Twin d m V R₁)
    (w₀ : Repair.transport (Reel.uncharged pack.1.tape φ pack.1.count) V = readable m pack.1.table) :
    Regrade.PartialRead m d (Branched.start (convert pack).1 0) pack.1.table φ R₁ := by
  have p : Pine.FullRecord m pack.1.tape (currentPin m (Branched.start (convert pack).1 0))
      (piles m (Branched.start (convert pack).1 0)) := by
    refine ⟨b.form,fun i => ?_⟩
    rw [← z i]
    exact (Cedar.played h i).symm
  obtain ⟨k,τ',β,p',Q,B,H,b'⟩ := a₀
  have j : k = m := b'.size.symm.trans h
  subst k
  refine ⟨_,_,p,d₁,?_,v₀,w₀⟩
  exact Reel.orderly b'.order.kept.taped b'.count

theorem submatrix {x' : Tableau F} (b : Archived a α q x' true g)
    (s₀ : Laurel.Preserved n (proxy x f) (proxy x' g) (Pine.plain n f μ))
    (r₀ : Maps e g t) (a' : ∀ i, μ (e i) ↔ φ i) :
    (Reel.uncharged f μ f.1).submatrix e e = Reel.uncharged t φ t.1 := by
  obtain ⟨_,_,_,j,_⟩ := b.stored
  have o := Reel.orderly j.taped b.length
  have h := Reed.same s₀
  rw [h.untouched le_rfl,h.size,r₀.size,Reed.cut r₀ o a' le_rfl]

theorem marked_iff {e₀ : T ⊆ S} (h : Restart.Maps ν (a.restrict e₀) e)
    (b : Names (layout ν) v) (q : Names a₁ v) (V : Selection p) :
    ∀ i, touch a V (e i) ↔ touch a₁ V i := by
  intro i
  refine ⟨guide h b q V i,?_⟩
  intro z
  obtain ⟨j,u,t,y⟩ := a₁.real.mp z
  have k : e ((layout ν).leg (j,t)) = a.leg (j,t) := h.pair _
  exact a.real.mpr ⟨j,u,t,(congrArg e (y.trans (legs b q _).symm)).trans k⟩


end NR15.Cone
