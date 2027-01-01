import FastLDMI.Global.Signal.Descend
import FastLDMI.Global.Badge.Duo

/-! # Marked positions on a component with no prescribed enumeration -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder Badge
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)} {o : W ≃ U} {s : Slots U}
    {D : Finset V} {J : Finset U} {E : Finset W}


def localize (e : U → V) (D : Finset V) :=
  univ.filter fun i => e i ∈ D

@[simp] theorem localize_mem (e : U → V) (D : Finset V) (i : U) :
    i ∈ localize e D ↔ e i ∈ D := mem_filter.trans (and_iff_right (mem_univ _))

def Token (P : Input V K) (C : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (X : Info V K) (D : Finset V) (i : V) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (e : U → V) (k j : U),
    Span C e ∧ e k = h ∧ e j = i ∧
    Hit (X.read e) k (P.tile e q L) (· ⊆ univ) (localize e D) j

theorem Token.mem (u : Token P C h q L X D i) : C i := by
  obtain ⟨U,_,_,e,k,j,t,_,rfl,_⟩ := u
  exact t.mem j

theorem Token.empty (u : Token P C h q L X D i) (d : Solved P C h q L X)
    (f : ∀ {W : Type} [Fintype W] [DecidableEq W] {g : W → V},
      Span C g → ∀ k, g k = h → Firm k (P.tile g q L)) :
    i = h ↔ ¬ ∃ j ∈ D, C j := by
  obtain ⟨U,_,_,e,k,j,t,rfl,rfl,v⟩ := u
  obtain ⟨w,y⟩ := d.correct t k rfl
  rw [t.inj.eq_iff,v.empty w y (f t k rfl)]
  constructor
  · rintro u ⟨r,m,p⟩
    obtain ⟨s,rfl⟩ := t.fill _ p
    exact (notMem_empty s) (u ▸ ((localize_mem _ _ _).mpr m))
  intro n
  exact eq_empty_iff_forall_notMem.mpr fun j m => n ⟨_,(localize_mem ..).mp m,t.mem j⟩

theorem Tracks.out {t : Slots W} {f : U → K} {A : Matrix U U K}
    (a : Relabel.Frame o t s)
    (v : Tracks (pull o u) t (A.submatrix o o) (f ∘ o) E r) :
    Tracks u s A f (E.image o) (o r) := by
  obtain ⟨z,x,m,n,p⟩ := v
  obtain ⟨x,rfl⟩ : ∃ y : U → K, y ∘ o = x := ⟨x ∘ o.symm,by ext; simp⟩
  have c := Relabel.image o E
  have b := pull_same o u
  rw [b.row,Relabel.dot] at n
  refine ⟨a.symm.allowed (Relabel.pullback c) z,x,(a.success c).mp m,n,?_⟩
  intro i t k
  obtain ⟨j,rfl⟩ := o.surjective i
  have h := p j ((b.indices _).mpr t) (fun b => k (congrArg o b))
  rwa [b.row,Relabel.dot] at h

end
end FastLDMI.Global.Signal
