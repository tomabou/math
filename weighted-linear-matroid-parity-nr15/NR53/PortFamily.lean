import NR53.OldGates
import NR53.PortEnd
import NR53.StackCut

/-! A protected gate and its mate form an unchanged part under the actual inspection with arbitrary shortening guards. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H}
  {x x' : Cabinet F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {f : Fin n → Prop} {m : Fin n → Fin n} {Z : Finset (Fin n)}

namespace Portals
variable (b : Portals R x P f m) (w : Look R x P)

section

include b

theorem kept (h : f i) :
    w.guide.pin (R.ofAxis i) = i ∧ w.guide.vec (m i) = axis F (m i) ∧
    w.guide.vec i = axis F i ∧ w.guide.velocity (m i) = -1 ∧
    w.guide.velocity i = 1 := by
  have q := (b.trimmed_single h).keeps w.res (b.no_test h w) w.guide
  change w.guide.pin (R.ofAxis i) = R.hub (R.ofAxis i) ∧
    w.guide.vec (m i) = axis F (m i) ∧
    w.guide.vec (R.hub (R.ofAxis i)) = axis F (R.hub (R.ofAxis i)) ∧
    w.guide.velocity (m i) = -1 ∧ w.guide.velocity (R.hub (R.ofAxis i)) = 1 at q
  rwa [b.head i h] at q

theorem fixed (h : f i) : w.guide.stage.pin i = i := by
  have a := (b.trimmed_single h).full w.res
  exact (ite_eq_left a).trans (b.kept w h).1

theorem alone (h : f i) (e : w.guide.point j = i) : R.ofAxis i = R.ofAxis j :=
  (b.trimmed_single h).alone w.res (b.no_test h w)
    (w.guide.group.mp ((b.kept w h).1.trans e.symm))

theorem separate (h : f i) : w.guide.stage.pin j = i ↔ R.ofAxis i = R.ofAxis j := by
  conv => lhs; rhs; rw [← b.fixed w h]
  rw [w.guide.joined]
  exact ⟨fun e => b.alone w h (e.trans (b.kept w h).1),
    fun e => (congrArg w.guide.pin e).symm⟩

theorem alternatives (h : f i) (e : R.ofAxis i = R.ofAxis j) :
    j = i ∨ j = m i := by
  rcases R.cover j with u|⟨k,rfl⟩
  · left; rw [u,← e,b.head _ h]
  · exact Or.inr ((b.single i h).only _ e.symm)

theorem still (h : f i) (e : w.guide.point j = i) :
    w.guide.vec j = axis F j := by
  rcases b.alternatives h (b.alone w h e) with rfl|rfl
  · exact (b.kept w h).2.2.1
  · exact (b.kept w h).2.1

theorem pulled (z : Fin n → F) (s : ∀ i, ¬f i → z i = 0) :
    w.guide.pullRow z = z := by
  ext j
  by_cases h : f (w.guide.point j)
  · rw [Guide.pullRow,b.still w h rfl,dot_axis]
  · rw [Guide.pullRow,Guide.vec,dotProduct_sub,dotProduct_smul,dot_axis,
      dot_axis,s _ h,smul_zero,sub_zero]

theorem silent : IsolatedRows (w.guide.outside D.B) f := by
  intro i h j
  rw [Guide.outside,Matrix.of_apply,(b.kept w h).2.2.1,axis_dot,
    b.gates.silent.null h,ite_self]

theorem guarded (a : i ∈ protectedAxes f m) :
    ∃ j, f j ∧ R.ofAxis j = R.ofAxis i := by
  rcases a with ⟨j,h,rfl|rfl⟩
  · exact ⟨_,h,rfl⟩
  · exact ⟨j,h,(b.single _ h).mate.1.symm⟩

theorem pin (a : i ∈ protectedAxes f m) : w.guide.stage.pin i = Wedge.home R i := by
  obtain ⟨j,h,e⟩ := b.guarded a
  rw [(b.separate w h).mpr e,Wedge.home,← e,b.head j h]

theorem hot (a : i ∈ protectedAxes f m) : w.guide.stage.level i = 2 := by
  obtain ⟨j,h,e⟩ := b.guarded a
  exact (w.guide.hot i).mpr (by change w.res.full (R.ofAxis i); rw [← e]; exact (b.trimmed_single h).full w.res)

theorem no_peel (i : Fin n) (a : i ∈ protectedAxes f m) : ¬ w.opening (w.parts.ofAxis i) :=
  fun q => by have := w.shortening i q; have := b.hot w a; omega

end

/-! The parts of temporary singletons remain rigid through both the change of basis and the simultaneous opening of other parts. -/
section

include b

theorem merge :
    Rigid R w.parts (protectedAxes f m) := by
  refine ⟨fun _ a => b.pin w a,?_⟩
  intro i a j
  obtain ⟨k,h,e⟩ := b.guarded a
  change w.guide.toHead j = w.guide.toHead i ↔ _
  rw [Subtype.ext_iff]
  change w.guide.stage.pin j = w.guide.stage.pin i ↔ _
  rw [(b.separate w h).mpr e,b.separate w h,e,eq_comm]

theorem rigid :
    Rigid R w.peel.hubs (protectedAxes f m) :=
  (b.merge w).trans (w.peel.rigid (b.no_peel w))

theorem vec (a : i ∈ protectedAxes f m) : w.guide.vec i = axis F i := by
  rcases a with ⟨j,h,rfl|rfl⟩
  · exact (b.kept w h).2.2.1
  · exact (b.kept w h).2.1

theorem mute :
    (w.guide.combined D.form).Silent (protectedAxes f m) := by
  intro i a
  refine ⟨?_,?_⟩
  · change w.guide.forward (axis F i) = _
    have r := b.vec w a
    rw [w.guide.coeff_pin] at r
    rw [w.guide.entry,sub_eq_self.mp r,add_zero]
  · intro j
    change (matrixForm (w.guide.internal_alt D.form)).val _ _ = _
    rw [matrix_at,Guide.internal,of_apply]
    split
    next e => exact b.stack.clean i j (((b.merge w).cells i a j).mp (Subtype.ext e.symm)).symm
    · rfl

theorem mirror :
    let G := protectedAxes f m
    Mirror G (Join P (working R G))
      (Join w.peel.parts (working w.peel.hubs G)) (matrixForm D.form) (matrixForm w.peel.alt) := by
  let G := protectedAxes f m
  have r : Skew.Hubs.Shape (startHubs R x.1.1) (evalAt n x.1.1.1.2) (paint n x.1.1) P :=
    ⟨(w.state.saved.shape paint_odd).real,(w.state.saved.shape paint_odd).place⟩
  refine Mirror.trans ?_ (w.peel.mirror (b.no_peel w))
  rw [← (b.merge w).inverse (f:=w.guide.boss) w.guide.boss_axis]
  apply (w.guide.combined D.form).by_groups (f:=w.guide.boss) (b.mute w) _
    (r.central paint_odd) (fun k => Save.kept w.guide k D.form r b.stack.clean)
  intro k u d a t c
  exact (r.place k c).more (by
    intro i e
    rw [Set.mem_ofPred_eq,← w.guide.boss_axis,show (startHubs R x.1.1).ofAxis i = k from e])

end

/-! A gate is silent in both contact forms. Neither a merge nor a simultaneous exposure of old components changes its source, trial row, or fee. -/
section

include b

theorem fixed_source (h : f i) :
    w.peel.hubs.hub (w.peel.hubs.ofAxis i) = i :=
  ((b.rigid w).fixed _ ⟨i,h,Or.inl rfl⟩).trans (b.head i h)

theorem ray (z : Fin n → F) (s : ∀ i, ¬f i → z i = 0) :
    w.peel.ray (w.guide.pullRow z) = z := by
  rw [b.pulled w z s]
  funext i
  rw [w.peel.ray_at]
  by_cases h : f (Wedge.home w.parts i)
  · have p : ¬w.opening (w.parts.ofAxis (Wedge.home w.parts i)) :=
      b.no_peel w _ ⟨_,h,Or.inl rfl⟩
    rw [Wedge.home,w.parts.own] at p
    rw [(w.peel.trivial i p).1,zero_mul,add_zero]
  · rw [s _ h,mul_zero,add_zero]

theorem same_fee (h : f i) :
    fees w.peel.hubs w.peel.parts (axis F i) = fees R P (axis F i) := by
  have q := w.equal_fees (axis F i)
  rwa [b.ray w _ (fun j a => Pi.single_eq_of_ne (fun e : j = i => a (e.symm ▸ h)) _)] at q

theorem gates_after : AllGates w.peel.family f := by
  refine ⟨?_,?_,?_⟩
  · intro i h j
    have r := w.peel.row (b.no_peel w) (i:=i) ⟨i,h,Or.inl rfl⟩
    change w.peel.mat i j = 0
    rw [r,w.peel.ray_at]
    change w.guide.outside D.B i j + _ * w.guide.outside D.B i _ = 0
    rw [b.silent w i h,b.silent w i h,mul_zero,zero_add]
  · change ∀ i, f i → w.peel.ray (w.guide.pullRow D.c) i = 1
    rw [b.ray w _ b.gates.offGate];exact b.gates.onGate
  · change ∀ i, ¬ f i → w.peel.ray (w.guide.pullRow D.c) i = 0
    rw [b.ray w _ b.gates.offGate];exact b.gates.offGate

theorem next_gate (h : f i) : SingleGate w.peel.hubs (w.peel.hubs.ofAxis i) (m i) := by
  have t := b.gates_after w
  refine ⟨?_,?_,?_⟩
  · rw [b.fixed_source w h,t.onGate _ h];exact one_ne_zero
  · intro j
    rw [b.fixed_source w h,t.silent _ h j]
  · intro j v
    have e := ((b.rigid w).cells i ⟨i,h,Or.inl rfl⟩ (w.peel.hubs.tip j)).mp v
    apply (b.alternatives h e.symm).resolve_left
    intro a
    exact w.peel.hubs.diff j (by
      rw [a,b.fixed_source w h])

include w in
theorem target : targetPrice (hopBack x).1.1 = targetPrice x.1.1 := by
  have t : elapsed x ≤ x.1.1.2.2.1 := w.le
  change 2*((↑(x.1.1.2.2.1 - elapsed x):ℤ) - (x.1.1.2.1 - ↑(elapsed x))) = _
  unfold targetPrice
  omega

theorem advance : Portals w.peel.hubs (hopBack x) w.peel.parts f m := by
  refine ⟨w.next,b.gates_after w,fun _ => b.fixed_source w,fun _ => b.next_gate w,?_,?_⟩
  · intro i h
    change x.1.1.2.1 - (elapsed x:ℤ) + evalAt n (climb x).1.1.1.2 i = 0
    rw [w.priced,Look.price,Guide.advance,(b.kept w h).2.2.2.2,mul_one]
    have a : x.1.1.2.1 + evalAt n x.1.1.1.2 i = 0 := b.free i h
    omega
  · intro i h
    rw [b.target w,b.same_fee w h]
    exact b.bound i h

end

end Portals

/-! The one execution transports every scalar singleton test and the entire unconditioned fee family. It also gives an ordinary terminal graph. -/
section

namespace Portals
variable (b : Portals R x P f m) (w : Look R x P)
include b

include w in
theorem same_owed (z : Mates f m Z) : owed (hopBack x).1.1 Z = owed x.1.1 Z := by
  unfold owed
  congr 1
  apply sum_congr rfl
  intro i h
  obtain ⟨j,a,rfl⟩ := z _ h
  change evalAt n (climb x).1.1.1.2 (m j) - (↑(x.1.1.2.2.1 - elapsed x):ℤ) = _
  rw [w.priced,Look.price,Guide.advance,(b.kept w a).2.2.2.1]
  have p : elapsed x ≤ x.1.1.2.2.1 := w.le
  omega

end Portals

theorem Walk.portals (j : Walk R x P x') (b : Portals R x P f m)
    (inj : Function.Injective R.tip) :
    ∃ (V K : Type) (_ : Fintype V) (_ : Fintype K) (N : Family F (Fin n) V)
      (S : Hubs N K) (Q : K → FamilyOut F (Fin n)),
      Portals S x' Q f m ∧ Function.Injective S.tip ∧
      Rigid R S (protectedAxes f m) ∧
      Mirror (protectedAxes f m) (Join P (others R f)) (Join Q (others S f))
        (matrixForm D.form) (matrixForm N.form) ∧
      (∀ i, f i → fees S Q (axis F i) = fees R P (axis F i)) ∧
      ∀ Z, Mates f m Z → owed x'.1.1 Z = owed x.1.1 Z := by
  induction j with
  | @stop U H u h D R x P a e =>
    exact ⟨U,H,u,h,D,R,P,b,inj,⟨fun _ _ => rfl,fun _ _ _ => Iff.rfl⟩,
      ⟨fun _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  | @step U H u D R x v P w _ ih =>
    obtain ⟨V,K,c,d,N,S,Q,a,y,h,t,s,p⟩ := ih (b.advance w) Subtype.val_injective
    have g := b.mirror w
    dsimp only at g
    rw [b.away,(b.advance w).away] at g
    exact ⟨V,K,c,d,N,S,Q,a,y,(b.rigid w).trans h,g.trans t,
      fun i l => (s i l).trans (b.same_fee w l),fun _ z => (p _ z).trans (b.same_owed w z)⟩

theorem Walk.graph (j : Walk R x P x') (b : Portals R x P f m)
    (inj : Function.Injective R.tip) :
    ∃ (V K : Type) (_ : Fintype V) (_ : Fintype K) (N : Family F (Fin n) V)
      (S : Hubs N K), EndGraph S (litData x'.1.1) f m ∧ Function.Injective S.tip ∧
        ∀ Z, Mates f m Z → (enables R x.1.1 P f Z ↔ acceptsSet S f Z) := by
  obtain ⟨V,K,c,d,N,S,Q,a,y,_,h,_,p⟩ := j.portals b inj
  refine ⟨V,K,c,d,_,startHubs S x'.1.1,a.graph,y,fun Z z => ?_⟩
  rw [← a.reached j.finished.1 Z,enables,enables,p _ z]
  apply h.scalar Z.toList
  intro i hi
  obtain ⟨l,u,t⟩ := z i (mem_toList.mp hi)
  exact ⟨l,u,Or.inr t.symm⟩

end

end NR53.Front
