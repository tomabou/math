import NR15.Tier.TdStored
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}
open NR53.Repair
variable {K : Matrix (Fin n) (Fin n) F} {σ : Option (Fin n × Fin n)}
  {f : Fin n → F}
local notation "px" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "py" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst (hopBack x)))))
local notation "rx" => startHubs R (Prod.fst (Prod.fst x))
local notation "ry" => w.peel.hubs
local notation "M" => TickMatrix w
local notation "d" => elapsed x

structure Fire (w : Look R x P) (color : Fin n → Bool) (h : Fin n) : Prop where
  core : Core w.guide color h
  pin : w.guide.point h = h

theorem Fire.leader (u : Fire w color h) (a : InCore R h k) :
    w.guide.point k = h :=
  (congrArg w.guide.pin (show R.ofAxis k = R.ofAxis h from a)).trans u.pin

theorem Fire.hot (u : Fire w color h) (a : w.guide.point k = h) :
    w.guide.stage.level k = 2 ∧ w.guide.stage.pin k = h := by
  have z := (w.res.same (w.guide.group.mp (a.trans u.pin.symm))).mpr u.core.live
  exact ⟨(w.guide.hot _).mpr z,(ite_eq_left z).trans a⟩

theorem Fire.safe (u : Fire w color h) (a : w.guide.point k = h) :
    ¬w.opening (w.parts.ofAxis k) := by
  rw [StepView.marked,Recording.dueNow,(u.hot a).1]
  simp

theorem Fire.post (u : Fire w color h) (a : w.guide.point k = h) :
    w.peel.pin k = h := (intact (u.safe a)).1.trans (u.hot a).2

theorem Fire.joined (u : Fire w color h) : InCore ry h k ↔ w.guide.point k = h := by
  refine ⟨fun a => ?_,fun a => Subtype.ext ((u.post a).trans (u.post u.pin).symm)⟩
  have e : w.peel.pin k = w.peel.pin h := congrArg Subtype.val a
  have z : w.parts.ofAxis k = w.parts.ofAxis h :=
    (w.peel.parent k).symm.trans ((congrArg w.parts.ofAxis e).trans (w.peel.parent h))
  exact (w.guide.joined.mp (congrArg Subtype.val z)).trans u.pin

theorem Fire.black (u : Fire w color h) (b : color k = true) :
    InCore R h k ↔ InCore ry h k := by
  rw [u.joined]
  refine ⟨u.leader,fun a => u.core.black _ b (fun e => ?_)⟩
  exact w.res.inactive e ((w.guide.hot _).mp (u.hot a).1)

theorem Fire.axis (u : Fire w color h) (a : w.guide.point k = h) :
    M k = Skew.axis F k - w.guide.coeff k • Skew.axis F h := by
  rw [steady (u.safe a),Guide.vec,a]

theorem Fire.boss (u : Fire w color h) : M h = Skew.axis F h := by
  rw [u.axis u.pin,Guide.coeff,ite_eq_right (fun v => v.2 u.pin.symm),zero_smul,sub_zero]

theorem Fire.wage (u : Fire w color h) : py h = px h + d := by
  rw [peel_price w,Look.price,Guide.advance,w.guide.speed,(u.hot u.pin).1,(u.hot u.pin).2]
  simp

theorem Fire.lower (u : Fire w color h) (a : w.guide.point k = h) (e : k ≠ h) :
    py k = px k - d := by
  rw [peel_price w,Look.price,Guide.advance,w.guide.speed,(u.hot a).1,(u.hot a).2]
  simp [Ne.symm e,sub_eq_add_neg]

end NR15.Chamber
