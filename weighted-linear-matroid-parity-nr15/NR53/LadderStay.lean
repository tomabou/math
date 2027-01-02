import NR53.LadderOpening
import NR53.OpenKept

/-! A surviving part needs only its designated pair. The change of orientation is an exterior sign, including when the active coordinate is the pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {i j : I} {k : H}
  {V G : Type} {C : Family F I V} {S : Hubs C G}
  {x y : Ext F (I → F)} {z b c : I → F}
namespace Ladder
variable {T : Finset U} {L L' : Set H}

variable (q : Opening R S) {f : H → G} {M : Set G} {p : I → ℤ} {u : ℤ}

variable {g : G} {Y : Set (Ext F (I → F))} {J : Set I}

variable {A : I → Prop}

def Pair (R : Hubs D H) (i j : I) (e : U) :=
  (R.tip e = i ∧ R.hub (R.tag e) = j) ∨ (R.tip e = j ∧ R.hub (R.tag e) = i)

theorem pair (a : R.ofAxis i = R.ofAxis j)
    (d : i ≠ j) (b : i = R.hub (R.ofAxis i) ∨ j = R.hub (R.ofAxis j)) :
    ∃ e, Pair R i j e := by
  rcases b with e|e
  · rcases R.cover j with h|⟨t,h⟩
    · exact (d (e.trans ((congrArg R.hub a).trans h.symm))).elim
    exact ⟨t,.inr ⟨h,by rw [tag,h,← a];exact e.symm⟩⟩
  · rcases R.cover i with h|⟨t,h⟩
    · exact (d (h.trans ((congrArg R.hub a).trans e.symm))).elim
    exact ⟨t,.inl ⟨h,by rw [tag,h,a];exact e.symm⟩⟩

theorem stay {e : U} (t : Pair R i j e) (d : f (R.tag e) = g)
    (a : p i + p j = 0)
    (m : q.send (bothEnds R e) = bothEnds R e) :
    Local (R:=R) q f p g i {e} (axis F j) := by
  intro T y
  have b : Mix (choices R T) {h | f h = g} (bothEnds R e) := by
    simpa only [mul_one] using Mix.take (A:=choices R T) (S:={h | f h = g})
      (h:=R.tag e) (x:=bothEnds R e) d (Or.inr ⟨e,y (mem_singleton_self e),rfl,rfl⟩) (.empty _)
  rcases t with ⟨s,v⟩|⟨s,v⟩
  · exact pair_term q b (m.trans (by rw [bothEnds,s,v])) a
  · have z := pair_term q b (i:=j) (j:=i) (m.trans (by rw [bothEnds,s,v]))
      ((add_comm _ _).trans a)
    rw [basisElt,gen_swap]
    exact Submodule.neg_mem _ z

theorem fixed_pair {e : U} (a : f (R.tag e) = g)
    (h : ∀ i, f (R.ofAxis i) = g → q.lift (axis F i) = axis F i)
    (d : ∀ i j, f (R.ofAxis i) = g → f (R.ofAxis j) = g →
      q.localForm.val (axis F i) (axis F j) = 0) :
    q.send (bothEnds R e) = bothEnds R e := by
  have l : f (R.ofAxis (R.hub (R.tag e))) = g := by rw [R.own,a]
  rw [bothEnds,SplitForm.send,on_pair_C,d _ _ a l,zero_smul,add_zero,
    map_mul,basisElt,basisElt,push_gen,push_gen,h _ a,h _ l]

end Ladder
end NR53.Wedge
