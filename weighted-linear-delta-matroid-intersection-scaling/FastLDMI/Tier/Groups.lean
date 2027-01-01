import FastLDMI.Tier.Stage

/-! # Groups and local changes determined by a scan -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}

namespace Move
variable (z : Move P Y x M d u θ)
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


theorem where_group (h : V) : PartOf x.m All (Group d h) := by
  refine ⟨fun _ _ => trivial,fun i j _ _ g b => ?_⟩
  change d.group j = h
  rw [← z.stable j,← g,z.stable i]
  exact b

theorem seed (p : d.mode h = .full) (w : d.group h = h) : Seed (Group d h) h x.toBed d.row := by
  obtain ⟨_,c,f⟩ := z.plan
  have a (i : V) (g : d.group i = h) : x.q i % 2 = c % 2 :=
    f.graded.live (by rw [z.same (g.trans w.symm),p]; decide)
  refine ⟨w,by rw [← w]; exact f.shape.normal p,?_,fun i b => (a _ w).trans (a i b).symm,?_⟩
  · intro i b n
    have y := f.graded.mono n
    rw [show d.group i = h from b] at y; exact y
  intro U _ _ e s k b m g
  have j := f.power h p w
  have s₀ : Span (fun i => d.group i = h) e := s
  obtain ⟨y,v⟩ := (Span.subtype (fun i => d.group i = h)).equiv s₀
  have t : y (⟨h,w⟩ : Part d.group h) = k := s.inj ((v _).trans b.symm)
  rw [← t]
  apply j.transport y
  · intro i
    apply s.inj
    rw [g,v,v]
    rfl
  · intro i r
    change tight _ _ i.val r.val = _
    simp only [tight,lead_apply,Pi.neg_apply,Function.comp_apply,submatrix_apply,v]
  intro i
  change d.row i.val = d.row (e (y i))
  rw [v]

theorem shift_full (p : d.mode h = .full) (w : d.group h = h) :
    Shift (Group d h) h x.q (d.next x.m x.q u) u := by
  intro i b
  have y : d.mode i = .full := (z.same (Eq.trans b w.symm)).trans p
  have f : d.group i = h := b
  simp only [Decision.next,Decision.step,y,f]
  by_cases v : i = h <;> simp [v,Ne.symm,sub_eq_add_neg]


theorem shift_pin (p : d.mode h = .pin) :
    Shift (fun i => x.m i = h) h x.q (d.next x.m x.q u) (-u) := by
  intro i b
  have y : d.mode i = .pin := by rw [← z.same (z.stable i),b,p]
  simp only [Decision.next,Decision.step,y,b]
  by_cases v : i = h <;> simp [v,Ne.symm,sub_eq_add_neg]


theorem local_old : Local x.m M := fun _ _ => z.old.block _ _ trivial trivial

theorem local_lower : Local d.group M := by
  intro i j n
  change d.group (slot i) = d.group (slot j)
  rw [← z.stable (slot i),← z.stable (slot j),show x.m (slot i) = x.m (slot j) from z.local_old n]

omit z [Fintype V] in
theorem inside (d : Decision V K) (x : Store V K) : LocalTo d.group (d.inside x.B) := by
  intro i j n
  by_contra e
  exact n (by simp [Decision.inside,e])

theorem local_up : Local d.group (stageMap x d M) :=
  ((Local.basis z.consistent.localForward).mul (Local.slide (inside d x))).mul z.local_lower

theorem local_new : Local (rename x d) (stageMap x d M) :=
  fun _ _ n => z.rename_iff.mpr (z.local_up n)

theorem contact : slide (d.outer x.B) * stageMap x d M =
    basis d.forward * (slide x.B * M) := by
  obtain ⟨_,_,a⟩ := z.plan
  have k (A : Matrix V V K) : basis d.forward * slide A =
      slide (d.transformed A) * basis d.forward := by
    rw [basis_slide z.consistent.unit]
    simp only [z.consistent.inv,Decision.transformed]
  rw [stageMap,k,a.shape.inside_eq,← Matrix.mul_assoc,← Matrix.mul_assoc,slide_mul,
    Decision.outer,sub_add_cancel,← Matrix.mul_assoc,k,Matrix.mul_assoc]

theorem between (i j : V) (n : d.outer x.B i j ≠ 0) : rename x d i ≠ rename x d j := by
  intro e
  have y := z.rename_iff.mp e
  have p := (d.outside n).1.resolve_left (not_not.mpr y)
  have v (k : V) (b : d.mode k ≠ .full) : d.rate k = 0 := by simp [Decision.rate,z.blank b]
  have m : x.B i j = 0 := by
    by_contra b
    exact z.old.border _ _ trivial trivial b (z.single p y)
  have k := (d.outside n).2
  rw [Motion.Code.sparse,v i p,v j (by rw [← z.same y]; exact p),m] at k
  exact k (by ring)

end Move

end
end FastLDMI.Tier
