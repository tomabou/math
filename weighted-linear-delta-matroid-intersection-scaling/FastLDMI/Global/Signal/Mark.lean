import FastLDMI.Global.Signal.Token

/-! # Exact locality of the coordinates selected at a marked fork -/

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


def Chosen (P : Input V K) (C : V → Prop) (x : Bed V K) (L : Matrix V V K)
    (X : Info V K) (D : Finset V) (v : V) :=
  Token P (region C x.m (x.m v)) (x.m v) x.q L X D v

structure Traced (P : Input V K) (C : V → Prop) (x : Bed V K) (L : Matrix V V K)
    (X : Info V K) (D : Finset V) (e : U → V) (J : Finset U) : Prop where
  chosen : ∀ y ∈ J, Chosen P C x L X D (e y)
  touched : ∀ y ∈ J, ∃ v ∈ D, C v ∧ x.m v = x.m (e y)
  through : ∀ v ∈ D, C v → ∃ y ∈ J, x.m (e y) = x.m v

theorem Traced.out (m : ∀ i, e (o i) = g i) (z : Traced P C x L X D g E) :
    Traced P C x L X D e (E.image o) := by
  constructor
  · intro y t; obtain ⟨y,u,rfl⟩ := mem_image.mp t
    rw [m]; exact z.chosen y u
  · intro y t; obtain ⟨y,u,rfl⟩ := mem_image.mp t
    rw [m]; exact z.touched y u
  intro v a b
  obtain ⟨y,p,h⟩ := z.through v a b
  exact ⟨o y,mem_image_of_mem _ p,by rw [m,h]⟩

theorem token (a : Surface P C x L) (s : Span C e)
    {i : Names (x.m ∘ e)} (z : ∀ j, e (heads j).val = j.val) (y : Part (NamesAt x e) i)
    (v : Hit (X.read (fun j : Part (NamesAt x e) i => e j.val)) (heads i)
      (Outputs P x L e i) (cutMask (NamesAt x e) univ i)
      (Arms.parts (NamesAt x e) (localize e D) i) y) :
    Token P (region C x.m i.val) i.val x.q L X D (e y.val) := by
  have cut : Arms.parts (NamesAt x e) (localize e D) i =
      localize (fun j : Part (NamesAt x e) i => e j.val) D := by
    ext j; exact (mem_cut ..).trans ((localize_mem ..).trans (localize_mem (fun j : Part (NamesAt x e) i => e j.val) D j).symm)
  have f : cutMask (NamesAt x e) univ i = (· ⊆ univ) := by
    funext J
    exact propext (iff_of_true (fun _ _ => (mem_cut _).mpr (mem_univ _)) (subset_univ _))
  rw [f,cut] at v
  exact ⟨_,_,_,_,_,_,a.child s i,z i,rfl,v⟩

end
end FastLDMI.Global.Signal
