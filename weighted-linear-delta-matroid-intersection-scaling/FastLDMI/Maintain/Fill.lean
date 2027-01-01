import FastLDMI.Maintain.Groups

/-! # Making a new branch at a strict merge -/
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

theorem view (h : V) : Forest P (Group d h) x L := by
  apply z.old.trim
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

theorem grow (p : d.mode h = .full) (w : d.group h = h) (s : Many x d h) :
    Real P (Group d h) h (d.next x.m x.q u) (d.forward * L) (.fork u d.row x.toBed x.nodes) := by
  have v := z.view h
  have a := z.seed p w
  exact .fork (a.form v.toSurface z.alt (z.consistent.retouch a.normalized _) z.time.positive
    (z.shift_full p w) s (z.nontrivial s w)) v.stored

theorem node (m : x.m h = h) :
    Real P (fun i => x.m i = h) h x.q L (x.nodes h) := by
  have v := z.old.stored h trivial
  rw [m] at v
  have t : region All x.m h = (fun i => x.m i = h) := by ext; simp [region,All]
  rwa [t] at v

theorem still (m : x.m h = h) (p : d.mode h = .off) :
    Real P (fun i => x.m i = h) h (d.next x.m x.q u) (d.forward * L) (x.nodes h) := by
  have f (i) (a : x.m i = h) : d.mode i = .off := by rw [← z.same (z.stable i),a,p]
  refine (z.node m).congr rfl ⟨fun i a => ?_,fun i j a _ => z.unchanged (by rw [f _ a]; decide) j⟩
  simp [Decision.next,Decision.step,f i a]

theorem shift_pin (p : d.mode h = .pin) :
    Shift (fun i => x.m i = h) h x.q (d.next x.m x.q u) (-u) := by
  intro i b
  have y : d.mode i = .pin := by rw [← z.same (z.stable i),b,p]
  simp only [Decision.next,Decision.step,y,b]
  by_cases v : i = h <;> simp [v,Ne.symm,sub_eq_add_neg]

end
end FastLDMI.Arbor.Change
