import NR15.Mast.Ceiling
import NR15.Mast.Broad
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


variable {γ : Fin n → Bool} {N M₀ h₀ D₁ : ℕ}
set_option maxHeartbeats 1200000 in
theorem measured (z₀ : Source A w J S τ₀ C q z)
    (c : Branched.Chart A w J S L z R P f M g)
    (a : Bands.Level.Sound n (start z 0)) (t₀ : Aux.tall N M₀ h₀ D₁ n (start z 0))
    (u : 0 < N) (co : ∀ i, γ i = true ↔ i.val < z.1.1.1.1.2) :
    Stature n γ (2*(h₀+1)) D₁ (initialArchive z) := by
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

  have y (k) (l : k ∈ centers (Wedge.home R) (Set.range (layout τ₀).leg)) :
      Shelf (Front.paint n (start z 0).1.1) (nowPrice n z) (piles n (start z 0))
        k (part (Wedge.home R) k) (P (R.ofAxis k)) := by
    rw [Reader.segment _ l.2]
    have v := t.saved (R.ofAxis k)
    rw [show R.hub (R.ofAxis k) = k from l.2] at v
    exact v
  exact collect_caps t.depth e (z₀.flat_other c) (fun i => by simp [Wedge.home,R.own]) b y
    (fun k l => cap a co u (y k l) (fun i _ => t.depth i) (base b k)
      (fun i _ => top_level t₀ i))


end NR15.Mast
