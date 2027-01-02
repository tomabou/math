import NR53.RapidUnits
import NR53.StreakSource

/-! Link the postorder specification to the live depot and its cumulative scalar fields. -/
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

def Rounds.Summed (z : Depot F) := ∀ i, i < z.1.1.1.1.1 → Pile.Sums i (z.2 i)

def runsReady (z : Depot F) := Collect.Rapid.Good z.1.1.1.1.1 (unroll z)

theorem live_shelves {a root : Fin n → Fin n} {h : Fin n → Pile F} {L : Set (Fin n)}
    {T : Fin n → FamilyOut F (Fin n)} {z : Roll.Layer F} {p : Fin n → ℤ} {u : Fin n → Fin n → F}
    (m : View C root h a B u) (t : ∀ i, TrueDepth (h i))
    (e : ∀ i, i ∈ L ↔ a i ∈ L) (d : ∀ i ∉ L, (h i).2.1 = 0)
    (q : Roll.Shows z s p h a)
    (y : ∀ k ∈ centers a L, Shelf s p h k (part a k) (T k))
    (x : ∀ i : Fin n, Pile.Sums i.val (z.2.2 i.val)) :
    Collect.Rapid.Good n z := by
  have f (k) (_ : k ∈ centers a L) : Past h (startPrices h a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have c : Collect.Covers z a p h (centers a L) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    intro i b
    rw [(q.saved _).height]
    exact d _ (fun h => b ⟨(e _).mp h,m.fixed i⟩)
  exact ⟨x,_,_,_,_,_,_,_,c,y,f⟩

theorem Source.reader_ready (z₀ : Source A w J S τ C s z) (c : Chart A w J S L z R P f m g)
    (a : Rounds.Summed z) : runsReady z := by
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
  unfold runsReady
  rw [c.length]
  rw [← z₀.filed.trace.paint] at b
  refine live_shelves (T:=fun i => P (R.ofAxis i)) v t.depth e (z₀.flat_other c) b ?_
    (fun i => a _ (i.isLt.trans_eq c.length.symm))
  intro k l
  rw [Reader.segment _ l.2]
  have r := t.saved (R.ofAxis k)
  rw [show R.hub (R.ofAxis k) = k from l.2] at r
  exact r

theorem Full.reader_ready (b : Full A w L J S l (z,x,v) d₀) (a : Rounds.Summed z) :
    runsReady z := by
  obtain ⟨n,τ,C,s,h,_⟩ := b.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,c⟩ := b.ready
  have y : N = n := c.length.symm.trans h.filed.length
  subst N
  exact h.reader_ready c a

end NR53.Branched
