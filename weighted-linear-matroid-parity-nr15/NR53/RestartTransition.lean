import NR53.RestartRange
import NR53.RestartSubset
import NR53.RestartCopy
import NR53.SheetArrange

/-! The retained singletons and dormant partners have stable row bits through the pivot. Derive the old bits from the very same filed view used for extraction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}

section
variable {z : Depot F} {U V : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D V}
  {P : V → FamilyOut F (Fin n)} {φ : Fin n → Prop} {g₀ : ↥S → Fin n}
  {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase

def Colors (τ : Reprice.Task (Ordinary.Name p S) n) (x : Tableau F) :=
  (∀ i, leafBits n x (Units τ i) = true) ∧ ∃ b, ∀ i, leafBits n x (gate τ i) = b

theorem colors (c : Branched.Chart A w J S L z R P φ g g₀)
    (h : Filed τ C s z) (v : Light S z) (t : InSync (layout τ) C s x) :
    Colors τ x := by
  have m : signs (leafBits n x) = signs (side (small n z.1.1.1.1.2)) :=
    t.axes.trans h.trace.paint.symm
  have a : leafBits n x = side (small n z.1.1.1.1.2) := by
    funext i
    have e := congrFun m i
    unfold signs at e
    cases y : leafBits n x i <;> cases w : side (small n z.1.1.1.1.2) i <;>
      simp [y,w] at e ⊢
  obtain ⟨q,b⟩ := c.stack.root.data.mono
  unfold Colors
  rw [a]
  refine ⟨fun i => ?_,q,fun i => b _ ?_⟩
  · rw [side_eq]
    exact decide_eq_true ((h.addr i) ▸ v.2 i)
  · rw [← c.stack.root.data.input]
    exact (h.support _).mpr ⟨i,rfl⟩

theorem stable (b : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T)
    (z : i ∉ a.used (J ∆ K) T) :
    leafBits n (replace (revision n r p v l u x)) i = leafBits n x i := by
  obtain ⟨C,s,m,q,_⟩ := b.form
  obtain ⟨B,k,y,_⟩ := m.pivot b.cost e
  have f := Flip.correct (b.names.valid b.mask c m q e) k y.alt
  exact (f.color i).trans ((ite_eq_right (by simpa only [List.mem_reverse] using z)).trans
    (q.color i).symm)

theorem not_unit (a : Layout p S n) (J : Selection p) (e : T ⊆ S) (i : ↥T) :
    (a.restrict e).unit i ∉ a.used J T := by
  rw [Layout.used,List.mem_append,a.real,a.single]
  rintro (⟨j,_,k,y⟩|⟨j,h,y⟩)
  · exact (a.restrict e).apart _ i y.symm
  · exact h (by rw [a.inj y];exact i.property)

theorem not_gate (τ : Reprice.Task (Ordinary.Name p S) n) (J : Selection p) (T : Selection r)
    (i : ↥S) : gate τ i ∉ (layout τ).used J T := by
  rw [Layout.used,List.mem_append,Layout.real,Layout.single]
  rintro (⟨j,_,k,y⟩|⟨j,_,y⟩)
  · exact gate_out τ i ⟨(j,k),y.symm⟩
  · exact unit_active τ j ⟨i,y⟩

end

/-! At a tight answer, the actual pivot, postorder archive and reindexing form a fresh tableau for the reduced set of singles. -/
section
variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}

def refresh (z : Request F) := clean (package (copy z))

end

end NR53.Branched.Restart
