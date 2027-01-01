import FastLDMI.Blocking.Layers

/-!
Restriction to an arbitrary finite list of coordinates. This
formulation allows auxiliary padding, so the relabelling only needs
to be injective on the selected set.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset

structure Relabel {U V : Type} (S : Finset U) (T : Finset V) (f : U → V) : Prop where
  mem : ∀ ⦃i⦄, i ∈ S → f i ∈ T
  inj : ∀ ⦃i j⦄, i ∈ S → j ∈ S → f i = f j → i = j
  onto : ∀ j ∈ T, ∃ i ∈ S, f i = j

namespace Relabel
variable {U V W K : Type} {S : Finset U} {T : Finset V} {f : U → V}

theorem size (h : Relabel S T f) : S.card = T.card :=
  card_bij (fun i _ => f i) (fun _ hi => h.mem hi)
    (fun _ hi _ hj => h.inj hi hj) (by intro j hj; obtain ⟨i,hi,k⟩ := h.onto _ hj; exact ⟨i,hi,k⟩)

theorem sum [AddCommMonoid K] (h : Relabel S T f) (u : U → K) (v : V → K)
    (e : ∀ i ∈ S, u i = v (f i)) :
    ∑ i ∈ S, u i = ∑ j ∈ T, v j :=
  sum_bij (fun i _ => f i) (fun _ hi => h.mem hi)
    (fun _ hi _ hj => h.inj hi hj) (by intro j hj; obtain ⟨i,hi,k⟩ := h.onto _ hj; exact ⟨i,hi,k⟩) e

theorem trans {J : Finset W} {g : V → W} (h : Relabel S T f) (k : Relabel T J g) :
    Relabel S J (g ∘ f) where
  mem _ hi := k.mem (h.mem hi)
  inj _ _ hi hj e := h.inj hi hj (k.inj (h.mem hi) (h.mem hj) e)
  onto j hj := by
    obtain ⟨x,hx,rfl⟩ := k.onto _ hj
    obtain ⟨y,hy,rfl⟩ := h.onto _ hx
    exact ⟨_,hy,rfl⟩

theorem on_image [DecidableEq V] (S : Finset U) (f : U → V) (e : Function.Injective f) :
    Relabel S (S.image f) f :=
  ⟨fun _ hi => mem_image_of_mem _ hi,fun _ _ _ _ => @e _ _,fun _ hj => mem_image.mp hj⟩

variable [DecidableEq U] [DecidableEq V]

theorem erase (h : Relabel S T f) {i : U} (hi : i ∈ S) :
    Relabel (S.erase i) (T.erase (f i)) f where
  mem j hj := by
    obtain ⟨e,jS⟩ := mem_erase.mp hj
    exact mem_erase.mpr ⟨fun q => e (h.inj jS hi q),h.mem jS⟩
  inj _ _ hi hj := h.inj (mem_erase.mp hi).2 (mem_erase.mp hj).2
  onto j hj := by
    obtain ⟨e,jT⟩ := mem_erase.mp hj
    obtain ⟨k,hk,rfl⟩ := h.onto j jT
    exact ⟨k,mem_erase.mpr ⟨fun q => e (congrArg f q),hk⟩,rfl⟩

variable [Field K] [Fintype U] [Fintype V] {A : Mat U K} {B : Mat V K}

theorem reg (h : Relabel S T f) (e : ∀ i ∈ S, ∀ j ∈ S, A i j = B (f i) (f j)) :
    Reg A S ↔ Reg B T := by
  let M : Mat S K := fun i j => A i.val j.val
  have p : (univ : Finset S).image (fun i => i.val) = S := by ext i; simp
  have q : (univ : Finset S).image (fun i => f i.val) = T := by
    ext j
    constructor
    · rintro hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      exact h.mem i.property
    intro hj
    obtain ⟨i,hi,rfl⟩ := h.onto _ hj
    exact mem_image_of_mem _ (mem_univ (⟨i,hi⟩ : S))
  have z := reg_image (A := M) (B := A) (s := univ) Subtype.val_injective (by intros; rfl)
  have w := reg_image (A := M) (B := B) (s := univ) (j := fun i => f i.val)
    (fun i j b => Subtype.ext (h.inj i.property j.property b))
    (fun i _ j _ => e _ i.property _ j.property)
  rw [p] at z
  rw [q] at w
  exact z.trans w.symm

omit [DecidableEq V] in
theorem pull_null (h : Relabel S T f) (e : ∀ i ∈ S, ∀ j ∈ S, A i j = B (f i) (f j))
    {v : V → K} (p : Null B T v) :
    Null A S (fun i => if i ∈ S then v (f i) else 0) := by
  let u := fun i => if i ∈ S then v (f i) else 0
  have s : Supp S u := fun i hi => if_neg hi
  refine ⟨s,fun i hi => ?_⟩
  rw [mv_sum _ s,← p.2 (f i) (h.mem hi),mv_sum _ p.1]
  exact h.sum _ _ fun j hj => by simp [u,hj,e i hi j hj]

theorem cofs (h : Relabel S T f) (a : Alt A) (b : Alt B)
    (e : ∀ i ∈ S, ∀ j ∈ S, A i j = B (f i) (f j)) :
    Ray (cof A S) (fun i => if i ∈ S then cof B T (f i) else 0) := by
  have c (i : U) (hi : i ∈ S) : cof A S i ≠ 0 ↔ cof B T (f i) ≠ 0 := by
    rw [cof_ne a,cof_ne b,and_iff_right hi,and_iff_right (h.mem hi)]
    exact (h.erase hi).reg (fun _ hx _ hy => e _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2)
  by_cases p : ∃ i, cof A S i ≠ 0
  · obtain ⟨i,hi⟩ := p
    have t := ((cof_ne a).mp hi).1
    exact null_ray a hi (h.pull_null e (cof_null b T)) ⟨i,by rw [if_pos t]; exact (c i t).mp hi⟩
  push Not at p
  refine ⟨1,one_ne_zero,fun i => ?_⟩
  by_cases k : i ∈ S
  · have z := not_ne_iff.mp (mt (c _ k).mpr (not_not.mpr (p i)))
    simp [k,p,z]
  simp [k,p]

theorem output (h : Relabel S T f) (a : Alt A) (b : Alt B)
    (e : ∀ i ∈ S, ∀ j ∈ S, A i j = B (f i) (f j))
    {u : U → W → K} {v : V → W → K} (g : ∀ i ∈ S, u i = v (f i)) :
    Ray (mix u S (cof A S)) (mix v T (cof B T)) := by
  obtain ⟨r,z,d⟩ := h.cofs a b e
  refine ⟨r,z,fun x => ?_⟩
  unfold mix
  rw [mul_sum]
  apply h.sum
  intro i hi
  simp only [d,hi,if_true,g i hi,mul_assoc]

end Relabel
end FastLDMI.Blocking
