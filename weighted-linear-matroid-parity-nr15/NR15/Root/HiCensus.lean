import NR15.Root.HiGuide
import NR15.Mast.Broad
import NR15.Root.HiOrigins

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

theorem catalog (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : Rounds.Summed z) (s : z.1.1.1.1.1 = n) :
    Catalog n (Branched.start z 0) (initialArchive z) := by
  have c : Collect.Rapid.Good z.1.1.1.1.1 (unroll z) := a₀.reader_ready b₀
  rw [s] at c
  exact ⟨old_legal a₀ s,Cedar.extracted c⟩

theorem thick (z₀ : Branched.Source A w J S τ C q z)
    (c : Branched.Chart A w J S L z R P f M g)
    (a : Level.Sound n (Branched.start z 0)) (o : Bound.Broad n (Branched.start z 0)) :
    Thick n (initialArchive z) := by
  obtain ⟨xs,⟨h,q⟩,b⟩ := Mast.collected z₀ c a o
  intro k r
  have t : k < (xs.map Spin.Fold.Slip.domain).length := by rwa [List.length_map,← h]
  obtain ⟨x,m,e⟩ := List.mem_map.mp ((Canopy.names_read q).contains t)
  rw [← e]
  exact b x m

theorem sound (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : Branched.anchored z) (s : z.1.1.1.1.1 = n) :
    Level.Sound n (Branched.start z 0) := s ▸ Rounds.key_sound a₀.ready b₀

theorem quote (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (s : z.1.1.1.1.1 = n) :
    Quotes.Exact n (Branched.start z 0) x.2 := s ▸ a₀.split

theorem represented (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : Branched.anchored z) (s : z.1.1.1.1.1 = n)
    (o : Bound.Broad n (Branched.start z 0)) : Thick n (initialArchive z) ∧
    (∃ r, Twig.Archive (Branched.start z 0) r (readable n x)) ∧
    ∀ i : Fin n, (3 < (z.2 i.val).2.1 → ∃ t : Fin p × Bool,
      (if t.2 then v.2.1 (v.1 t.1.val) else v.1 t.1.val) = i.val) ∧ TrueDepth (z.2 i.val) := by
  obtain ⟨m,τ,C,q,g,d,_,e⟩ := a₀.shared
  have t : m = n := g.filed.length.symm.trans s
  subst m
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,c⟩ := a₀.ready
  have p₀ : N = n := c.length.symm.trans s
  subst N
  have h := sound a₀ b₀ s
  refine ⟨thick g c h o,⟨Recording.label τ,?_⟩,fun i => ⟨?_,g.filed.trace.depth i⟩⟩
  · rw [e.fields]
    exact Twig.archive g c h o
  intro y
  have m : i ∈ Set.range (layout τ).leg :=
    Classical.byContradiction (fun a => (g.flat_other c i a).not_gt ((by decide : 0 < 3).trans y))
  obtain ⟨⟨i,b⟩,rfl⟩ := m
  exact ⟨(i,b),by cases b;exact d.names.tip _;exact d.names.other _⟩

end Logbook
end NR15.Root.High
