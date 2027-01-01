import FastLDMI.Frontier.Good

/-!
# Substitution in a partially sealed forest

We keep arbitrary local restrictions on the real supports. A replacement
is required to answer only tests satisfied by the supplied reference ray.
The other children, including an arbitrary combination of exposed and
sealed data, may be fixed throughout this substitution.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle
noncomputable section

variable {V I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]
  {g : V → I} {T : Table.Tables g K} {a : Heads g}
  {S : Table V K} {h : V} {J : Finset V} {q : V → ℤ} {P E : Rep V K}
  {A : Prop} {D : Finset V → Prop} {v f r : V → K} {B : Matrix V V K}
  {M : ∀ i, Finset (Part g i) → Prop} {R : Family g K} {l : ℤ}

def Allows (S : Table V K) (D : Finset V → Prop) (P : Rep V K) :=
  ∃ J, S.legal J ∧ D J ∧ S.Exact J P

def allParts (g : V → I) (M : ∀ i, Finset (Part g i) → Prop) (J : Finset V) :=
  ∀ i, M i (cut g i J)

structure Covers (S : Table V K) (D : Finset V → Prop) (h : V) (P : Rep V K) : Prop where
  plane : Plane P
  ray : ∃ v, Ray h v P
  test : ∀ r, Tests P h r → ∃ Q, Allows S D Q ∧ Tests Q h r

theorem Allows.offers (c : Allows S D P) : S.offers P := by
  obtain ⟨J,j,_,e⟩ := c
  exact ⟨J,j,e⟩

theorem Allows.join (s : ∀ i, (T i).Safe) (k : ∀ i, Allows (T i) (M i) (R i)) :
    Allows (Table.join g T) (allParts g M) (direct g R) := by
  choose J j m h using k
  refine ⟨paste g J,fun i => ?_,fun i => ?_,Table.exact_join s (fun i => ?_)⟩
  · rw [cut_paste]; exact j i
  · rw [cut_paste]; exact m i
  · rw [cut_paste]; exact h i

theorem Covers.direct (ok : S.Good h) (e : Allows S D P) : Covers S D h P :=
  ⟨ok.full.plane _ e.offers,ok.full.lines _ e.offers,fun _ k => ⟨P,e,k⟩⟩

theorem Covers.free (ok : S.Good h) (plane : Plane P) (ray : Ray h v P)
    (m : ∀ J, S.legal J → D J) : Covers S D h P := by
  refine ⟨plane,⟨v,ray⟩,?_⟩
  intro r pass
  have n : r ≠ 0 := fun e => ray.tests.mp pass (by rw [e,zero_dotProduct])
  obtain ⟨Q,⟨J,j,k⟩,t⟩ := ok.full.tests r n
  exact ⟨_,⟨J,j,m _ j,k⟩,t⟩

theorem Covers.mono {A : Finset V → Prop} (c : Covers S D h P)
    (m : ∀ J, S.legal J → D J → A J) : Covers S A h P := by
  refine ⟨c.plane,c.ray,?_⟩
  intro r pass
  obtain ⟨Q,⟨J,j,d,e⟩,t⟩ := c.test _ pass
  exact ⟨_,⟨J,j,m _ j d,e⟩,t⟩

theorem replace (s : ∀ i, (T i).Good (a i))
    (c : ∀ i, Covers (T i) (M i) (a i) (R i))
    (e : Plane E) (t : Apart (direct g R) E) :
    ∃ Q : Family g K, (∀ i, Allows (T i) (M i) (Q i)) ∧ Apart (direct g Q) E := by
  suffices ∀ u : Finset I, ∃ Q : Family g K, Apart (direct g Q) E ∧
      (∀ i, Plane (Q i)) ∧ (∀ i ∈ u, Allows (T i) (M i) (Q i)) ∧
      ∀ i ∉ u, Q i = R i by
    obtain ⟨Q,v,_,m,_⟩ := this univ
    exact ⟨_,fun i => m _ (mem_univ i),v⟩
  intro u
  induction u using Finset.induction_on with
  | empty => exact ⟨R,t,fun i => (c i).plane,by simp,fun _ _ => rfl⟩
  | @insert i u d ih =>
    obtain ⟨Q,v,q,b,m⟩ := ih
    have x : Covers (T i) (M i) (a i) (Q i) := (m _ d).symm ▸ c i
    obtain ⟨_,l⟩ := x.ray
    obtain ⟨r,_,p,detect⟩ := Bundle.detect e q v l
    obtain ⟨W,w,test⟩ := x.test r p
    obtain ⟨y,ray⟩ := (s i).full.lines _ w.offers
    let H := Function.update Q i W
    have eq : H i = W := Function.update_self ..
    have keep (j) (d : j ≠ i) : H j = Q j := Function.update_of_ne d _ _
    have plane : Plane (H i) := eq.symm ▸ (s i).full.plane _ w.offers
    refine ⟨H,(detect H y plane (eq.symm ▸ ray) (fun j z => (keep j z).symm)).mpr
      (eq.symm ▸ test),?_,?_,?_⟩
    · intro j
      by_cases z : j = i
      · subst j; exact plane
      rw [keep j z]; exact q j
    · intro j k
      by_cases z : j = i
      · subst j; exact eq.symm ▸ w
      rw [keep j z]; exact b j ((mem_insert.mp k).resolve_left z)
    · intro j k
      have o := not_or.mp (mt mem_insert.mpr k)
      exact (keep j o.1).trans (m j o.2)

theorem replace_test (s : ∀ i, (T i).Good (a i))
    (c : ∀ i, Covers (T i) (M i) (a i) (R i))
    (alt : Alt B) (n : f h = 1)
    (w : Tests (fuse h f B * direct g R) h r) :
    ∃ Q : Family g K, (∀ i, Allows (T i) (M i) (Q i)) ∧
      Tests (fuse h f B * direct g Q) h r := by
  have u := fuse_count n alt
  have d := Bundle.plane fun i => (c i).plane
  have m : Polar.Even (direct g R) := by
    apply Bundle.even
    intro i
    obtain ⟨_,k⟩ := (c i).ray
    exact ray_even (c i).plane k
  have e := u.even d m
  have l := u.toIso.map d
  have rn : r ≠ 0 := by
    intro z
    obtain ⟨x,p,y,v⟩ := over l e h
    exact v (w _ p y (by rw [z,zero_dotProduct]))
  obtain ⟨U,o⟩ := opposite_exists h r rn
  rw [o.test l e,u.toIso.pull] at w
  obtain ⟨Q,q,k⟩ := replace s c (u.toIso.inv.map o.plane) w
  have a := Bundle.plane fun i => (s i).full.plane _ (q i).offers
  have b := Bundle.even fun i => (s i).full.even (q i).offers
  rw [← u.toIso.pull,← o.test (u.toIso.map a) (u.even a b)] at k
  exact ⟨_,q,k⟩

end
end FastLDMI.Tier
