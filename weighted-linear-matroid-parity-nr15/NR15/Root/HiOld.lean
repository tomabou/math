import NR15.Root.HiImage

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

set_option maxHeartbeats 1700000 in
theorem illustration (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (h : z.1.1.1.1.1 = n) (k₀ : Window.Displays n z K₀) :
    ∃ C, Illustration n z x K₀ C := by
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
  obtain ⟨p₀,G,M,e₀,q₀,_⟩ := from_stack k.stack v₀.physical v₀.depth sep g.base.alt d
  obtain ⟨A₀,r,B₀,N₀,l₀,j₀⟩ := k₀
  have s₀ := view_change l₀ v₀.physical e₀ q₀
  subst B₀
  have y' : Quotes.Exact z.1.1.1.1.1 (Branched.start z 0) x.2 := a₀.split
  rw [h] at y'
  obtain ⟨_,m⟩ := Middle.detach q.length p₀ e₀ sep (funext y') r₀ (t.fields.trans q₀)
  obtain ⟨_,⟨_,m'⟩,b',_⟩ := Middle.strip m b (t.axes.symm ▸ t.pair)
  obtain ⟨_,_,_,o₀,f₀,_⟩ := m.saved
  obtain ⟨_,_,_,o₁,f₁,_⟩ := m'.saved
  refine ⟨G,j₀,?_,?_⟩
  · exact (t.fields.trans q₀).trans (congrArg (Uncut.change G) ((Old.final_basis o₀.taped m.size).trans f₀).symm)
  rw [Restart.normalized,h]
  change readable n (Middle.removed n x (initialArchive z)).1 =
    Uncut.change G (Old.basis n (Middle.removed n x (initialArchive z)).2
      (Middle.removed n x (initialArchive z)).2.1)
  have e : Old.basis n (Middle.removed n x (initialArchive z)).2
      (Middle.removed n x (initialArchive z)).2.1 =
      Gauge.relabel M (changeOf τ x (initialArchive z)) := (Old.final_basis o₁.taped m'.size).trans f₁
  rw [e,Gauge.relabel_chart,← q₀]
  exact b'.trans (congrArg (Repair.transport (changeOf τ x (initialArchive z))) t.fields)

end Logbook
end NR15.Root.High
