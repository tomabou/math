import NR53.CollectRoot
import NR53.SplitMove

/-! The output records for the live physical representation are extracted without choosing a layout or a tree at runtime. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}

def unroll (z : Depot F) := Roll.layer (start z 0)
def initialArchive (z : Depot F) := Collect.extract (unroll z)

set_option maxHeartbeats 1100000 in
theorem Source.issue (z₀ : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g) :
    ∃ α, Collect.Issued (Recording.label τ) (leafPrice n (start z 0))
      (nowPrice n z) s (Set.range (layout τ).leg) C D.B α (unroll z) := by
  have t := z₀.raw c
  obtain ⟨u,v⟩ := t.visible
  have e (i) : i ∈ Set.range (layout τ).leg ↔ Wedge.home R i ∈ Set.range (layout τ).leg := by
    rw [z₀.real_part c,z₀.real_part c,Wedge.home,R.own]
  have q := c.stack.root.data
  have b : Roll.Shows (unroll z) s (nowPrice n z) (piles n (start z 0)) (Wedge.home R) := by
    refine ⟨q.length,?_,q.hub,fun _ => rfl,fun _ => Pile.Same.refl _⟩
    intro i
    rw [← z₀.filed.trace.paint]
    simp [Front.paint,side,small,unroll,Roll.layer]
    rfl
  rw [leafPrice,(printed q).1,← z₀.filed.trace.paint]
  rw [← z₀.filed.trace.paint] at b
  refine Collect.full (T:=fun i => P (R.ofAxis i)) (Reader.binary τ) v D.form
    (fun i j w => t.clean i j ((home_iff _ _ _).mp w)) t.depth e (z₀.flat_other c)
    t.odd b ?_
  intro k l
  rw [Reader.segment _ l.2]
  have r := t.saved (R.ofAxis k)
  rw [show R.hub (R.ofAxis k) = k from l.2] at r
  exact r

set_option maxHeartbeats 1100000 in
theorem Source.archive (z₀ : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (t : InSync (layout τ) C s x) (b : Quotes.Exact n (start z 0) x.2) :
    ∃ α, Archived (layout τ) α (nowPrice n z) x false (initialArchive z) ∧
      (Collect.result (unroll z)).2 = α.nodes*(2*n+8)+n+3 := by
  obtain ⟨α,i⟩ := z₀.issue c
  have v := i.toVisible
  obtain ⟨h,u⟩ := located_pair t.pair v
  obtain ⟨Q,A₀,k,j,e,y⟩ := i.stored
  have p : (fun i : Fin n => x.2 i.val) = leafPrice n (start z 0) := funext b
  have a : signs (fun i : Fin n => x.1.2.1 i.val) = s := t.axes
  refine ⟨α,⟨h,by rw [a];exact u,?_,i.length,Q,A₀,matrixForm k,?_⟩,i.time⟩
  · intro i l
    rw [h.zone] at l
    exact (v.exposure i l).trans (b i).symm
  · rw [a,p,t.fields]
    refine ⟨j,?_,fun i j v => by rw [matrix_at,e _ _ v],y⟩
    rw [← z₀.filed.trace.paint]
    exact fun i j => (c.stack.root.priced i).lower j

end NR53.Branched
