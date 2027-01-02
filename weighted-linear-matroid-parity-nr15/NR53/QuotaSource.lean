import NR53.QuotaExtract
import NR53.StreakSource
import NR53.BandsSeed

/-! For any ordered search state, the compact archive has at most ten records per physical axis. -/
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
open Packing
variable {d₀ : IndexStack F} {I : Type*} {σ δ : ℝ}

theorem Source.tenfold (z₀ : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (o : anchored z) :
    (Reduce.Duo.pass z.1.1.1.1.1 (initialArchive z)).1 ≤ 10*z.1.1.1.1.1 := by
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
  have ord : Bands.Ordered n (start z 0) := by rw [← c.length];exact o
  have a := (Bands.neat q).mp ord
  rw [c.length]
  rw [← z₀.filed.trace.paint] at b
  refine Collect.compact_count (γ:=side (small n (start z 0).1.1.1.1.1.2)) (T:=fun i => P (R.ofAxis i)) v t.depth e (z₀.flat_other c) b ?_ ?_
  · intro k l
    rw [Reader.segment _ l.2]
    have r := t.saved (R.ofAxis k)
    rw [show R.hub (R.ofAxis k) = k from l.2] at r
    exact r
  intro k l
  rw [Reader.segment _ l.2]
  have x := a (R.ofAxis k)
  rw [show R.hub (R.ofAxis k) = k from l.2] at x
  exact x

theorem Full.tenfold (b : Full A w L J S l (z,x,v) d₀) (o : anchored z) :
    (Reduce.Duo.pass z.1.1.1.1.1 (initialArchive z)).1 ≤ 10*z.1.1.1.1.1 := by
  obtain ⟨n,τ,C,s,h,_⟩ := b.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,c⟩ := b.ready
  have y : N = n := c.length.symm.trans h.filed.length
  subst N
  exact h.tenfold c o
end NR53.Branched
