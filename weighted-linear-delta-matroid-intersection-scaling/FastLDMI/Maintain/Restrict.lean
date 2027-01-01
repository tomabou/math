import FastLDMI.Maintain.Release

/-!
# Restriction of the global inverse fan to a released component
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle Motion
noncomputable section
variable {V U K : Type} [Field K] [DecidableEq V] [Fintype V]
  [Fintype U] [DecidableEq U]
  {P : Input V K} {h i j : V} {L M : Matrix V V K}
  {x y : Store V K} {f : V → K} {e : U → V}

theorem Forest.of_all (a : Alt P.mat) (w : ∀ i, x.m (x.m i) = x.m i)
    (l : LocalTo x.m L) (u : IsUnit L.det) (b : x.B = exterior x.m L P.mat)
    (p : Respects (-x.q) x.q x.B)
    (r : ∀ i, Real P (fun j => x.m j = x.m i) (x.m i) x.q L (x.nodes (x.m i))) :
    Forest P All x L := by
  have h (i) : Real P (region All x.m (x.m i)) (x.m i) x.q L (x.nodes (x.m i)) := by
    have t : region All x.m (x.m i) = (fun j => x.m j = x.m i) := by ext; simp [region,All]
    rw [t]; exact r i
  refine ⟨⟨fun i _ => w i,fun i _ => (h i).face a,
    fun _ _ _ _ n => l n,fun _ _ _ _ n => p n,?_⟩,fun i _ => h i⟩
  intro U _ _ e s
  rw [b]; exact sub_exterior (fun _ _ _ => Iff.rfl) u s

namespace Pending
variable (p : Pending P x L)
include p

theorem agree (a : below x i = none) :
    Agrees (fun j => x.m j = x.m i) x.q x.q L ((undo x).forward * L) := by
  refine ⟨fun _ _ => rfl,fun j k t _ => Decision.unchanged p.undo_ok ?_ _ k⟩
  intro h z
  have e : x.m h = x.m i := Eq.trans z t
  simp [undo,below_eq e,a]

theorem retract (s : Span (fun j => x.m j = x.m i) e)
    (a : below x i = some (y,f)) (n : f (x.m i) = 1)
    (v : Retouch (fun j => x.m j = x.m i) (x.m i) f L M) :
    ((undo x).forward * L).submatrix e e = M.submatrix e e := by
  obtain ⟨k,b⟩ := s.fill _ (p.fixed i)
  have d : Borderless (fun j => x.m j = x.m i) (undo x).forward :=
    p.undo_ok.localForward.border _
  have r : (undo x).back.submatrix e e = fan k (f ∘ e) := by
    apply p.undo_ok.back_piece s b n
    intro j t
    have z : x.m j = x.m i := t
    simp [undo,below_eq z,a]
  rw [d.left s,v s k b,← r,← p.undo_ok.inv,← d.sub_inv s p.undo_ok.unit,
    ← Matrix.mul_assoc,mul_nonsing_inv _ (d.unit s p.undo_ok.unit),Matrix.one_mul]

theorem recover_agrees (a : below x i = some (y,f)) (n : f (x.m i) = 1)
    (v : Retouch (fun j => x.m j = x.m i) (x.m i) f L M)
    (same : ∀ j, x.m j = x.m i → x.q j = y.q j) :
    Agrees (fun j => x.m j = x.m i) y.q x.q M ((undo x).forward * L) := by
  refine ⟨same,fun j k b w => ?_⟩
  let C := fun j => x.m j = x.m i
  exact congrFun (congrFun (p.retract (Span.subtype C) a n v) ⟨j,b⟩) ⟨k,w⟩

theorem scatter_on (a : below x i = some (y,f)) {j} (c : x.m j = x.m i) :
    scatter x j = y.m j := by simp [scatter,below_eq c,a]

theorem released_region (a : below x i = some (y,f)) :
    (fun j => scatter x j = scatter x i) = region (fun j => x.m j = x.m i) y.m (y.m i) := by
  ext j
  by_cases e : x.m j = x.m i
  · simp [region,e,p.scatter_on a e,p.scatter_on a rfl]
  simp [region,e,p.apart e]

theorem released (i : V) :
    Real P (fun j => scatter x j = scatter x i) (scatter x i) x.q ((undo x).forward * L)
      (recover x (scatter x i)) := by
  cases a : below x i with
  | none =>
    have e : (fun j => scatter x j = scatter x i) = (fun j => x.m j = x.m i) := by
      ext j
      by_cases t : x.m j = x.m i
      · simp [scatter,below_eq t,t,a]
      exact iff_of_false (p.apart t) t
    rw [e,recover,below_eq (p.same i),a]
    have v : scatter x i = x.m i := by simp [scatter,a]
    rw [v]
    exact (p.closed a).congr rfl (p.agree a)
  | some w =>
    obtain ⟨y,f⟩ := w
    obtain ⟨M,b,n,_,q,v⟩ := p.opened a
    have k := p.recover_agrees a n v q
    rw [p.released_region a,recover,below_eq (p.same i),a,p.scatter_on a rfl]
    exact (b.stored _ rfl).congr rfl
      ⟨fun j s => k.1 j s.1,fun j t u z => k.2 _ _ u.1 z.1⟩

end Pending
end
end FastLDMI.Arbor
