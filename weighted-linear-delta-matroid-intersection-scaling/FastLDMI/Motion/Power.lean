import FastLDMI.Motion.Transport

/-!
# Full dimension for the actual merged groups
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Motion
open Polar Polar.Bundle Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t : Finset V} {i j : V}
  {q : V → ℤ} {c : ℤ} {s : State (H V) K} {d : Decision V K}

def localHead {m : V → V} {t : Finset V} {d : Decision V K}
    (w : Shape m t d) (i : V) (j : Part d.group i) : Part d.group i :=
  ⟨m j.val,(w.star _).trans j.property⟩

def CompleteGroups (w : Shape m t d) (B : Matrix V V K) :=
  ∀ i, d.mode i = .full → ∀ p : d.group i = i,
    Power (localHead w i) (B.submatrix Subtype.val Subtype.val)
      (⟨i,p⟩ : Part d.group i) (atV d.group i d.row)

namespace Base
noncomputable section
variable (u : Base m B t) (w : Stopped m B t) (x : s.Closed u.proper.model)
include x w

theorem real_name (i : V) (p : (plan m B t s).mode i = .full)
    (k : (plan m B t s).group i = i) : s.tag (inl i) = inl i := by
  have n : i ∉ t := fun g => by simp [plan,Motion.lower,g] at p
  obtain ⟨j,_,y⟩ := u.real w x.valid n
  simp only [plan,Motion.lower,y,erase,Sum.elim_inl,id_eq] at k
  rw [y,k]

theorem embed_group (i : V) (p : (plan m B t s).mode i = .full)
    (k : (plan m B t s).group i = i) :
    ∃ e : Part (plan m B t s).group i ≃ Part s.tag (inl i), ∀ j, (e j).val = inl j.val := by
  let f : Part (plan m B t s).group i → Part s.tag (inl i) := fun j =>
    ⟨inl j.val,((u.group_iff w x).mp (j.property.trans k.symm)).trans (u.real_name w x i p k)⟩
  have inj : Function.Injective f := fun j h y =>
    Subtype.ext (inl.inj (congrArg Subtype.val y))
  have onto : Function.Surjective f := by
    rintro ⟨j,b⟩
    cases j with
    | inl j =>
      have a : (plan m B t s).group j = i := by simp [plan,Motion.lower,b,erase]
      exact ⟨⟨j,a⟩,rfl⟩
    | inr j => rw [u.artificial_tag w x] at b; contradiction
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,fun _ => rfl⟩

theorem power : CompleteGroups (u.shape w x) B := by
  intro i f h
  have n : i ∉ t := fun g => by simp [plan,Motion.lower,g] at f
  have y : s.mode (inl i) = .full := by simpa [plan,Motion.lower,n] using f
  have r := u.real_name w x i f h
  let D := problem m B t
  let M : Part s.tag (inl i) → Part s.tag (inl i) := fun j =>
    ⟨D.hub j.val,(x.valid.shape.star _).trans j.property⟩
  have a := x.power u.proper y r M (fun _ => rfl)
  obtain ⟨e,b⟩ := u.embed_group w x i f h
  have z (j) : (e.symm j).val = erase j.val := by
    have g := b (e.symm j)
    rw [e.apply_symm_apply] at g
    rw [g]; rfl
  have left (j) : localHead (u.shape w x) i (e.symm j) = e.symm (M j) := by
    apply Subtype.ext
    have v : (e.symm j).val ∉ t := fun g => n
      ((u.reserved w x ((e.symm j).property.trans h.symm) g) ▸ g)
    have p : j.val = inl (e.symm j).val := by simpa using b (e.symm j)
    change m _ = _
    rw [z (M j)]
    change _ = erase (head m t j.val)
    rw [p,head,if_neg v]; rfl
  have q : e.symm ⟨inl i,r⟩ = (⟨i,h⟩ : Part (plan m B t s).group i) := by
    apply Subtype.ext; rw [z]; rfl
  rw [← q]
  apply a.transport e.symm left
  · intro j l
    have r : j.val = inl (e.symm j).val := by simpa using b (e.symm j)
    have k : l.val = inl (e.symm l).val := by simpa using b (e.symm l)
    rw [submatrix_apply,submatrix_apply,r,k]; rfl
  · intro j
    have r : j.val = inl (e.symm j).val := by simpa using b (e.symm j)
    change s.label D j.val = _
    rw [r]; rfl

end
end Base
end FastLDMI.Motion
