import NR15.Root.HiEmit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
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

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}
  {β γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {Q P : Fin n → ℤ}
  {z₀ : Cabinet F} {d₁ : Gap (Fin n)}
  {ν' : Reprice.Task (Ordinary.Name p S) n}
open NR53.Repair

section
variable {U H₀ : Type} [Fintype U] {F₀ : Family F (Fin n) U} {R₀ : Hubs F₀ H₀}
  {P₀ : H₀ → FamilyOut F (Fin n)} {z : Cabinet F}
theorem from_stack_local (b₀ : Respects d₁ z) (u : Stacked R₀ z P₀)
    (e : ∃ y, View C (Recording.label τ) (piles n z) (currentPin n z) (entries n z) y)
    (d : ∀ i, TrueDepth (piles n z i))
    (t : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (a : Alt C) (s₀ : Graded C (shade n z) Bool.not) :
    Middle.Proper n z ∧ ∃ K M, Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M ∧ C = Uncut.change K M ∧
      FrameOn d₁ z K := by
  have q := u.root.data
  have y := Phys.printed q
  obtain ⟨x,h⟩ := e
  have e₀ : Middle.Proper n z := by intro i;rw [y.1];exact q.hub i
  have r₀ : ∀ i, currentPin n z i = i →
      ∃ Q, Shelf (Branched.signs (shade n z)) (evalAt n z.1.1.1.2) (piles n z)
        i {j | currentPin n z j = i} Q := by
    rw [y.1]
    intro i t
    have f : {j | Wedge.home R₀ j = i} = {j | R₀.ofAxis j = R₀.ofAxis i} := by
      ext j
      exact (show Wedge.home R₀ j = i ↔ R₀.ofAxis j = R₀.ofAxis i from by rw [← home_iff,t])
    rw [f]
    refine ⟨P₀ (R₀.ofAxis i),?_⟩
    have b := u.saved (R₀.ofAxis i)
    rw [show R₀.hub (R₀.ofAxis i) = i from t] at b
    exact b
  have j₀ : ∀ i j, currentPin n z i = currentPin n z j → entries n z i j = 0 := by
    rw [y.1,y.2]
    exact fun i j m => u.clean _ _ ((home_iff _ _ _).mp m)
  have v : View C (Recording.label τ) (piles n z) (currentPin n z) (entries n z)
      (fun i => colsMap x (axis F i)) := by simp only [colsMap_axis];exact h
  obtain ⟨K,g,w,o⟩ := roots_available q.length e₀ v (columns_injective h r₀ d)
    (by rw [y.2];exact F₀.form) j₀ d t r₀ (by rw [y.1];exact u.root.same) a (graded_off s₀)
  refine ⟨e₀,K,_,g,w,b₀.same,?_⟩
  intro i j r b
  rw [o _ _ r] at b
  exact b₀.edge i j b


end

set_option maxHeartbeats 1200000 in
theorem scenery (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (h : z.1.1.1.1.1 = n) (g₀ : Respects d₁ (Branched.start z 0)) :
    ∃ τ B π C M, Branched.Filed (n:=n) τ B π z ∧
      Holds A w L J S (layout τ) z.1.1.1.1.2 v l x ∧
      Before τ (Branched.start z 0) x C (evalAt n z.1.1.2) M ∧
      FrameOn d₁ (Branched.start z 0) C := by
  obtain ⟨m,τ,C,s,g,b,_,t⟩ := a₀.shared
  have o : m = n := g.filed.length.symm.trans h
  subst m
  obtain ⟨N,U,H,i,j,D,R,P,y,a,c,k⟩ := a₀.ready
  have u : N = n := k.length.symm.trans h
  subst N
  have q := k.stack.root.data
  have v₀ := g.filed.trace
  have sep : Separate (Set.range (Branched.layout τ).leg) (currentPin n (Branched.start z 0))
      (piles n (Branched.start z 0)) := by
    refine ⟨?_,g.flat_other k⟩
    rw [(Phys.printed q).1]
    intro i
    rw [g.real_part k,g.real_part k,Wedge.home,R.own]
  have r₀ := painted_chart g.filed t
  have d : Graded C (Repair.shade n (Branched.start z 0)) Bool.not := by
    obtain ⟨_,_,_,u',_⟩ := b.form
    have y₀ : readColors n x = _ := funext u'.color
    rw [← t.fields,← r₀,y₀,same_board u']
    exact u'.graded

  obtain ⟨p₀,G,M,e₀,q₀,j⟩ := from_stack_local g₀ k.stack v₀.physical v₀.depth sep g.base.alt d
  have y' : Quotes.Exact z.1.1.1.1.1 (Branched.start z 0) x.2 := a₀.split
  rw [h] at y'
  exact ⟨τ,C,s,G,M,g.filed,b,
    ⟨h,p₀,sep,e₀,rfl,funext y',r₀,t.fields.trans q₀,t.axes.symm ▸ t.pair⟩,j⟩

end Logbook
end NR15.Root.High
