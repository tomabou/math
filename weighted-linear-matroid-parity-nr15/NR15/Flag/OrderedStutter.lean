import NR15.Flag.OrderedPlug

/-! A dormant part is a stutter in the chart induction. Its exact
ordered representatives and their labels can be carried literally. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}

open Pf.Tag.Setting NR15.Root
namespace TF


variable {u : z.Tops} {B : Finset L} {y : Channel F (Fin N)}
    (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    (snd : Sound (Recover.restore z.split q z.boss P) T R.hub) (m : k ∈ T)
    (old : Sound q (z.boss ⁻¹' T) z.hubs.hub)
    (e : ¬ Drain.active R h k)
    (a : z.boss u = k)

include a e in
theorem still : z.hubs.hub u = R.hub k := by
  have r : R.ofAxis u.val = k := a
  change u.val = _
  rw [← u.prop]
  simp [Peel.pin,r,(z.valid k).stays e,Front.still,Wedge.home]

include a e in
theorem isolated : Children z k = {u} := by
  ext v
  change z.boss v = k ↔ v = u
  exact ⟨fun t => Subtype.ext ((still e t).trans (still e a).symm),by rintro rfl;exact a⟩

include odd forgetful a e in
theorem fixed (t : applyAt (q u) B y) : meld z k y = y := by
  obtain ⟨w,b,x,d⟩ := t
  have c : OnAxes {i | z.hubs.ofAxis i = u} y := by
    refine OnAxes.in_span (V:=Wedge.stars F (z.hubs.hub u) _) ?_ (fun _ => on_star (z.hubs.own _))
    rw [← (realizes (z.loaded.shape odd) u).span]
    exact Submodule.subset_span ⟨_,_,_,Real forgetful d⟩
  have st : Wedge.push z.L₀ y = y := by
    apply c.fixed
    intro i m
    have r : R.ofAxis i = k := (z.belongs _).symm.trans ((congrArg z.boss m).trans a)
    rw [Peel.L₀,offset_axis]
    simp [supportAt,Peel.coeff,r,(z.valid k).stays e,Front.still,Wedge.home]
  rw [meld,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,intra z c,st,
    ← still e a]
  exact focused (z.loaded.shape odd) (Real forgetful d)

private theorem single_use {w b : ℤ} {x : Channel F (Fin N)}
    (r : Use q {u} B w b x y) (f : q u ∅ 0 0 1 1) : applyAt (q u) B y := by
  cases r with
  | empty => exact ⟨_,_,_,f⟩
  | take h g t =>
    rw [Set.mem_singleton_iff] at h
    subst_vars
    cases t with
    | empty => rw [union_empty,mul_one]; exact ⟨_,_,_,g⟩
    | take v => exact (v.2 v.1).elim

include saved odd forgetful snd m a e in
theorem same (f : q u ∅ 0 0 1 1) :
    applyAt (Recover.restore z.split q z.boss P k) = applyAt (q u) := by
  have b := step saved odd forgetful snd m
  funext B y
  apply propext
  constructor
  · rintro ⟨_,_,_,d⟩
    obtain ⟨_,_,_,t,g,rfl⟩ := b.back d
    rw [show {i | z.boss i = k} = {u} from isolated e a] at g
    have a' := single_use g f
    rwa [fixed odd forgetful e a a']
  intro h
  rw [← fixed odd forgetful e a h]
  obtain ⟨w,d,x,t⟩ := h
  have v := Use.take (S:={i | z.boss i = k}) (k:=u) (show z.boss u = k from a) t (.empty _)
  rw [union_empty,mul_one,mul_one] at v
  exact b.send v

include saved odd forgetful snd m a e in
theorem stutter {I : Type} [DecidableEq I] {l : I} {v : I → Fin N → F}
    {g : I → Finset L} {r : I → ℕ} (f : q u ∅ 0 0 1 1)
    (b : Box (q u) (z.hubs.hub u) l v g r) :
    Box (Recover.restore z.split q z.boss P k) (R.hub k) l v g r := by
  rw [← still e a]
  exact ⟨by rw [same saved odd forgetful snd m e a f]; exact b.terms,
    b.indep,b.order,b.last,b.clear,b.empty,b.free⟩

end TF
end NR15.Flag.Ordered
