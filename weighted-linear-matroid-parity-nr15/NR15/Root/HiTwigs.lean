import NR15.Root.HiSignal
import NR15.Root.HiOrigins
import NR15.Root.HiParallel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n r p h : ℕ} {A : Mat F r p}
  {J : Selection p} {S : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {C : Matrix (Fin n) (Fin n) F} {i : Fin n}
  {z y : Depot F} {x : Tableau F} {v : Addr} {l : Ordinary.Answer}
  {d₀ : Packing.IndexStack F} {live : Mem Bool} {b : Mem ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {M : Fin n → Fin n}
  {g : ↥S → Fin n} {τ : Reprice.Task (Ordinary.Name p S) n} {q : Fin n → ℤ}
open NR53.Phys.Bands

def Pinned (n : ℕ) (z : Depot F) (v : Addr) :=
  ∀ i : Fin n, 0 < (z.2 i.val).2.1 → bottom (Branched.start z 0) i = v.2.1 i.val

theorem links {x : Cabinet F} {μ : Fin n → Fin n} {j : Fin n}
    (a : Twig.Archive x μ C) (h : μ i = μ j) :
    Level.depth x i.val = Level.depth x j.val ∧ bottom x i = bottom x j := by
  let d := Level.depth x i.val
  obtain ⟨k,m⟩ := (Level.layers a.sound.own a.sound.order d).covers i le_rfl
  obtain ⟨_,_,_,_,_,_,_,_,q⟩ := (a.get m).tree
  have w := q.closed i m j h
  have y : d = Level.depth x j.val := by
    refine le_antisymm w.1 (le_of_not_gt ?_)
    intro t
    have l := Level.step ((Level.layers a.sound.own a.sound.order d).tree k ⟨_,w⟩) w t
    exact (lt_irrefl d) (l.1 i m)
  refine ⟨y,?_⟩
  unfold bottom
  rw [← y]
  exact m.2.trans w.2.symm

variable [NeZero n]

theorem named_leaf {T : Selection r} {a : Layout p T n}
    (z₀ : Branched.Source A w J S τ C q z)
    (c : Branched.Chart A w J S L z R P f M g)
    (s : Level.Sound n (Branched.start z 0)) (o : Bound.Broad n (Branched.start z 0))
    (m : Names (layout τ) v) (m₀ : Names a v) (u : Pinned n z v)
    (j : Fin p) (b : Bool) (d : 0 < (z.2 (a.leg (j,b)).val).2.1) :
    bottom (Branched.start z 0) (a.leg (j,b)) = (a.leg (j,true)).val := by
  rw [same_name m₀ m] at d ⊢
  have h : Recording.label τ ((layout τ).leg (j,b)) = Recording.label τ ((layout τ).leg (j,false)) := by
    cases b
    · rfl
    change τ.snd (τ.name (τ.snd (.inl j))) = τ.snd (τ.name (τ.fst (.inl j)))
    rw [τ.right,τ.left]
  obtain ⟨z₁,y⟩ := links (Twig.archive z₀ c s o) h
  have q : 0 < (z.2 ((layout τ).leg (j,false)).val).2.1 := d.trans_eq z₁
  rw [y,u _ q,← m.tip,m.other]

theorem pinned_real {T : Selection r} {a : Layout p T n}
    (a₀ : Branched.Full A w L J S l (z,x,v) d₀) (b₀ : Branched.anchored z)
    (o : Bound.Broad n (Branched.start z 0)) (m₀ : Names a v) (u : Pinned n z v)
    (s : z.1.1.1.1.1 = n) (j : Fin p) (b : Bool) (d : 0 < (z.2 (a.leg (j,b)).val).2.1) :
    bottom (Branched.start z 0) (a.leg (j,b)) = (a.leg (j,true)).val := by
  obtain ⟨m,τ,C,q,g,l₀,_⟩ := a₀.shared
  have t : m = n := g.filed.length.symm.trans s
  subst m
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,c⟩ := a₀.ready
  have p₀ : N = n := c.length.symm.trans s
  subst N
  have t := Rounds.key_sound a₀.ready b₀
  rw [s] at t
  exact named_leaf g c t o l₀.names m₀ u j b d

end Logbook
end NR15.Root.High
