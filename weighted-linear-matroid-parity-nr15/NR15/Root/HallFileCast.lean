import NR15.Root.HallPack

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}


variable {e' : ℕ → Role I F} {q : Section I F}

theorem Range.cast (d : Range V e) (p : ∀ i ∈ V, e' i = e i) : Range V e' := by
  refine ⟨?_,?_,?_⟩
  · intro i a j b k c
    rw [p i a,p j b,p k c]
    exact d.interval i a j b k c
  · intro i a j b
    rw [p i a,p j b]
    exact d.unique i a j b
  intro i a
  rw [weight,p i a]; exact d.localAt _ a

theorem File.cast (w : File K h ρ S U R V e) (p : ∀ i ∈ R, e' i = e i) :
    File K h ρ S U R V e' := by
  refine ⟨w.yard,w.apart,w.sub,w.rank,w.order,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i a; rw [p i (mem_sdiff.mp a).1]; exact w.source i a
  · intro l a
    obtain ⟨i,b,c⟩ := w.units _ a
    exact ⟨_,b,(p i (mem_sdiff.mp b).1).trans c⟩
  · intro i a; rw [p i (w.sub a)]; exact w.valid i a
  · intro i a; rw [p i (w.sub a)]; exact w.bounded i a
  · intro l a
    obtain ⟨i,b,c⟩ := w.covered _ a
    exact ⟨_,b,by rw [p _ (w.sub b)]; exact c⟩
  · intro i a j b; rw [p i a,p j b]; exact w.split i a j b
  · intro i a j b; rw [p i (w.sub a),p j (w.sub b)]; exact w.later i a j b

  · intro i a T l g L u N d x m
    obtain ⟨j,c,t,L',N',q⟩ := w.first i a _ _ _ _ _ _
      ((p _ (w.sub a)).symm.trans d) x m
    exact ⟨_,c,t,L',N',(p _ (w.sub c)).trans q⟩
  · intro i a T l g L u N d
    obtain ⟨j,c,L',w',q⟩ := w.base i a _ _ _ _ _ _ ((p _ (w.sub a)).symm.trans d)
    exact ⟨_,c,L',w',(p _ (w.sub c)).trans q⟩
  intro i a T l m d j b g
  obtain ⟨k,c,q,z⟩ := w.second i a _ _ _ ((p _ (w.sub a)).symm.trans d) j b g
  exact ⟨_,c,(p _ (w.sub c)).trans q,z⟩

theorem exposed_cast (v₀ : Pipe.Exposed R V (logical K e (incoming e)) H)
    (p : ∀ i ∈ R, e' i = e i) (a : V ⊆ R) :
    Pipe.Exposed R V (logical K e' (incoming e')) H := by
  refine ⟨v₀.sub,v₀.base,?_⟩
  intro j d g i b q
  have y := v₀.quiet j d g i b q
  simp only [logical,Tilt.col,incoming,patchRow,out,p i (v₀.sub b),p j (a d)]
  exact y

end NR15.Root.Hall
