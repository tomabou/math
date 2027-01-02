import NR15.Mast.Record
import NR53.LevelRounds
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mast

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
variable {κ : Replace.Packet F} {xs ys : List (Slip F (Fin n))}

open NR53.Phys.Reader
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {M : Fin n → Fin n}
  {g : ↥S → Fin n} {τ₀ : Reprice.Task (Ordinary.Name p S) n} {q : Fin n → ℤ}

set_option maxHeartbeats 1200000 in
theorem collected (z₀ : Source A w J S τ₀ C q z)
    (c : Branched.Chart A w J S L z R P f M g)
    (a : Bands.Level.Sound n (start z 0)) (o : Bound.Broad n (start z 0)) :
    ∃ xs, Reduce.Stack n (initialArchive z) xs ∧ Plain xs := by
  have t := z₀.raw c
  have e (i) : i ∈ Set.range (layout τ₀).leg ↔ Wedge.home R i ∈ Set.range (layout τ₀).leg := by
    rw [z₀.real_part c,z₀.real_part c,Wedge.home,R.own]
  have h := c.stack.root.data
  have b : Roll.Shows (unroll z) q (nowPrice n z) (piles n (start z 0)) (Wedge.home R) := by
    refine ⟨h.length,?_,h.hub,fun _ => rfl,fun _ => Pile.Same.refl _⟩
    intro i
    rw [← z₀.filed.trace.paint]
    simp [Front.paint,side,small,unroll,Roll.layer]
    rfl
  rw [← z₀.filed.trace.paint] at b
  refine record (T:=fun i => P (R.ofAxis i)) a o t.depth e (z₀.flat_other c)
    (fun i => by simp [Wedge.home,R.own]) b ?_
  intro k l
  rw [Reader.segment _ l.2]
  have v := t.saved (R.ofAxis k)
  rw [show R.hub (R.ofAxis k) = k from l.2] at v
  exact v

def Wide (z : Depot F) := Bound.Broad z.1.1.1.1.1 (start z 0)

theorem still (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (g₀ : anchored z) (o : Wide z) : Contact.Still z x := by
  have a := Rounds.key_sound a₀.ready g₀
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  unfold Wide at o
  unfold Contact.Still
  rw [h.filed.length] at a o ⊢
  obtain ⟨xs,q,b⟩ := collected h k a o
  unfold Restart.normalized
  rw [h.filed.length]
  exact b.stable q (Contact.holds g).2


end NR15.Mast
