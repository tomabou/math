import NR53.RibbonWalk
import NR53.BandsSeed

/-! For an anchored search state, extract pivot inheritance on the actual supports written by the archive program. -/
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
open Spin.Fold
variable {xs : List (Slip F (Fin n))} {β : Spin.Structure (Fin n)}
  {B₀ E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open Bands
variable {d₀ : Packing.IndexStack F}

def Organized (γ : Fin n → Bool) (t : Replace.Packet F) :=
  ∃ (G : Set (Fin n)) (xs : List (Slip F (Fin n))), Reduce.Stack n t xs ∧ Ribbon γ G (xs.map stamp)

set_option maxHeartbeats 1200000 in
theorem Source.organized (z₀ : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (b₀ : Bands.Ordered n (start z 0)) :
    Organized (Skew.Hubs.side (small n z.1.1.1.1.2)) (initialArchive z) := by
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
  rw [← z₀.filed.trace.paint] at b
  refine ⟨_,Collect.trace (T:=fun i => P (R.ofAxis i)) t.depth e (z₀.flat_other c) v.fixed b ?_ ?_⟩
  · intro k l
    rw [Reader.segment _ l.2]
    have r := t.saved (R.ofAxis k)
    rw [show R.hub (R.ofAxis k) = k from l.2] at r
    exact r
  intro k l
  rw [Reader.segment _ l.2]
  have r := (Bands.neat q).mp b₀ (R.ofAxis k)
  rw [show R.hub (R.ofAxis k) = k from l.2] at r
  exact r

theorem Full.organized (a₀ : Full A w L J S l (z,x,v) d₀) (b₀ : anchored z) :
    let n := z.1.1.1.1.1
    let d := z.1.1.1.1.2
    Organized (Skew.Hubs.side (small n d)) (initialArchive z) ∧ shades n x = signs (Skew.Hubs.side (small n d)) ∧
      d ≤ n := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,c⟩ := a₀.ready
  have y : N = n := c.length.symm.trans h.filed.length
  subst N
  dsimp only
  rw [anchored,h.filed.length] at b₀
  rw [h.filed.length]
  exact ⟨h.organized c b₀,m.axes.trans h.filed.trace.paint.symm,c.stack.root.data.bound⟩

end NR53.Branched
