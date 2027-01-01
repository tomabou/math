import FastLDMI.TS2.Projection.Scope

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Projection

open Compress Port
variable {V U K : Type} [DecidableEq V] [DecidableEq U] [Field K] [Fintype V] [Fintype U]
    {s : Slots V} {t : Slots U} {g : U → U} {e : U → V} {π : V → U}
    {B β : Matrix V V K} {A : Matrix U U K} {f y x : V → K} {r : U → K}
    {D R J : Finset V} {d b : Finset U} {w : V → ℕ} {p i j h : V} {k l : U}

theorem usable (s : Slots V) (B : Matrix V V K) (d : Finset V) :
    Reg (s.pair B) (d.disjSum d) → Distinct s.hub d := by
  exact fun h => ((reg_fold (j:=Star.pointer s.hub) (B:=B)
    (fun _ _ _ _ => rfl)).mp h).1

theorem legal {m : ℕ} {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f : Fin m → K}
    (u : s.Total B f) : Recursive.Legal (s.pair B) := by
  refine ⟨⟨fun i => u.alt.diag _,fun i j => u.alt.skew _ _⟩,?_⟩
  intro d r
  exact u.strict _ ⟨by rw [u.all];exact subset_univ _,usable s B d r⟩ r

def slots (g : U → U) : Slots U := ⟨g,univ,fun i => if i = g i then 0 else 1⟩

theorem slots_valid (w : ∀ i, g (g i) = g i) : (slots g).Valid := by
  refine ⟨w,fun _ => mem_univ _,fun i _ => ?_,?_⟩
  · simp [slots]
  intro i _ k n
  change k < if i = g i then 0 else 1 at n
  split at n
  · omega
  have : k = 0 := by omega
  exact ⟨g i,mem_univ _,w i,by simp [slots,this,w]⟩

theorem Scope.pure (z : Scope e s t D) (v : t.Valid) (u : s.Total B f) :
    t.Pure (B.submatrix e e) := by
  refine ⟨v,⟨fun _ => u.alt.diag _,fun _ _ => u.alt.skew _ _⟩,?_,?_⟩
  · intro i j k
    apply u.off
    rw [←z.hub,←z.hub,k]
  intro d a q
  have b : s.Allowed (d.image e) := ⟨by rw [u.all];exact subset_univ _,z.distinct.mp a.2⟩
  exact Finset.image_eq_empty.mp (u.strict _ b ((z.pair B d).mp q))

theorem Scope.isvalid (z : Scope e s (slots g) D) (t : s.Valid) :
    (slots g).Valid := by
  apply slots_valid
  intro i
  apply z.inj
  change e ((slots g).hub ((slots g).hub i)) = e ((slots g).hub i)
  rw [z.hub,z.hub,t.fixed]

lemma Scope.price (z : Scope e s t D) (w : V → ℕ) (d : Finset U) :
    score w (d.image e) = score (w ∘ e) d := sum_image z.inj.injOn

end Projection

end
end FastLDMI.TS2
