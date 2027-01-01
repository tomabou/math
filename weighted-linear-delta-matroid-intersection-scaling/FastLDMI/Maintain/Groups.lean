import FastLDMI.Maintain.Stage

/-! # Partition and contact equations at the temporary frontier -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor.Change
open Polar Motion
noncomputable section
variable {V K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {h i j : V} {L : Matrix V V K}
  {x : Store V K} {u : ℤ} {d : Decision V K}

variable (z : Arbor.Change P x L d u)
include z

theorem old_fixed (i : V) : x.m (x.m i) = x.m i := z.old.fixed _ trivial

theorem stable (i : V) : d.group (x.m i) = d.group i := by
  obtain ⟨_,_,p⟩ := z.plan
  exact p.shape.star i

theorem consistent : d.Coherent := by
  obtain ⟨_,_,p⟩ := z.plan
  exact p.shape.fix

theorem same (p : d.group i = d.group j) : d.mode i = d.mode j := by
  obtain ⟨_,_,f⟩ := z.plan
  exact f.shape.same p

theorem blank (p : d.mode i ≠ .full) : d.row i = 0 := by
  obtain ⟨_,_,f⟩ := z.plan
  exact f.shape.blank p

theorem single (p : d.mode i ≠ .full) (a : d.group i = d.group j) : x.m i = x.m j := by
  obtain ⟨_,_,f⟩ := z.plan
  exact f.shape.single a p

theorem single_iff (p : d.mode i ≠ .full) : d.group i = d.group j ↔ x.m i = x.m j := by
  refine ⟨z.single p,fun e => ?_⟩
  rw [← z.stable i,e,z.stable]

theorem rename_group (i : V) : d.group (rename x d i) = d.group i := by
  rw [rename]; split
  · exact z.consistent i
  exact z.stable i

theorem rename_iff : rename x d i = rename x d j ↔ d.group i = d.group j := by
  refine ⟨fun b => by rw [← z.rename_group i,b,z.rename_group],fun p => ?_⟩
  rw [rename,rename,z.same p,p]
  split
  · rfl
  exact (z.single (by assumption) p.symm).symm

theorem fixed (i : V) : rename x d (rename x d i) = rename x d i :=
  z.rename_iff.mpr (z.rename_group _)

theorem nontrivial (p : Many x d h) (w : d.group h = h) :
    ∀ i, d.group i = h → P.mate i ≠ i := by
  intro i e g
  have a (j : V) (t : d.group j = h) : j = i :=
    z.point (i := i) (fun _ n => z.old.isolated trivial g trivial n) _ (e.trans t.symm)
  obtain ⟨j,n,v⟩ := p
  exact v (by rw [a j n,a h w])

theorem old_region (p : rename x d h = h) (n : ¬Many x d h ∨ d.mode h ≠ .full) :
    x.m h = h ∧ (fun i => x.m i = h) = (fun i => rename x d i = h) := by
  have y : ∀ i, d.group i = d.group h → x.m i = x.m h := by
    intro i e
    by_cases b : d.mode h = .full
    · have v : d.group h = h := by simpa [rename,b] using p
      by_contra w; exact (n.resolve_right (not_not.mpr b)) ⟨i,e.trans v,w⟩
    exact (z.single b e.symm).symm
  have a : x.m h = h := by
    obtain ⟨_,_,a⟩ := z.plan
    by_cases b : d.mode h = .full
    · simpa [rename,b,a.fixed _ b y] using p
    simpa [rename,b] using p
  refine ⟨a,?_⟩
  ext i
  nth_rw 2 [← p]
  rw [z.rename_iff]
  exact ⟨fun e => by rw [← z.stable i,e],fun e => (y i e).trans a⟩

theorem root_region (p : rename x d h = h) (b : d.mode h = .full) :
    d.group h = h ∧ (fun i => rename x d i = h) = Group d h := by
  have a : d.group h = h := by simpa [rename,b] using p
  refine ⟨a,?_⟩
  ext i
  exact (show rename x d i = h ↔ d.group i = h by
    nth_rw 1 [← p]; rw [z.rename_iff,a])

theorem local_old : LocalTo x.m L := z.old.whole.1

theorem local_new : LocalTo (rename x d) (d.forward * L) := by
  have p : LocalTo d.group L := by
    intro i j n
    rw [← z.stable i,z.local_old n,z.stable]
  exact fun _ _ n => z.rename_iff.mpr (z.consistent.localForward.mul p n)

theorem unit : IsUnit (d.forward * L).det := by
  rw [det_mul]; exact z.consistent.unit.mul z.old.whole.2.1

theorem unchanged (p : d.mode i ≠ .full) (j : V) : (d.forward * L) i j = L i j :=
  Decision.unchanged z.consistent (fun k g => z.blank (by rw [z.same g]; exact p)) L j

theorem contact : d.outer x.B = exterior (rename x d) (d.forward * L) P.mat := by
  have v : ∀ a b, d.group a ≠ d.group b → x.B a b = Table.inBasis L (-P.mat) a b := by
    intro i j t
    have b : x.m i ≠ x.m j := fun w => t (by rw [← z.stable i,w,z.stable])
    rw [z.old.whole.2.2,exterior,of_apply,if_neg b]
  ext i j
  rw [Motion.Code.sparse_outer,exterior,of_apply,z.consistent.update]
  by_cases g : d.group i = d.group j
  · rw [if_pos (z.rename_iff.mpr g)]
    by_cases p : d.mode i = .full
    · rw [if_pos ⟨g,p⟩]
    have y (k : V) (b : d.mode k ≠ .full) : d.rate k = 0 := by simp [Decision.rate,z.blank b]
    have n : x.B i j = 0 := z.old.between trivial trivial (z.single p g)
    rw [if_neg (by tauto),Motion.Code.sparse,y i p,y j (by rw [← z.same g]; exact p),n]
    ring
  rw [if_neg (by tauto),if_neg (mt z.rename_iff.mp g)]
  exact z.consistent.congr g v

end
end FastLDMI.Arbor.Change
