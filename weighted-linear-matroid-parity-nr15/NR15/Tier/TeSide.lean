import NR15.Tier.TePay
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

local notation "sy" => startHubs ry (Prod.fst (Prod.fst (hopBack x)))
local notation "az" => Prod.fst (Prod.snd (Prod.fst (Prod.fst x)))

variable {t l : ℕ} {u : Moment F} {A : ArrayIn F}


structure Side (R : Hubs D H) (x : Cabinet F) (color : Fin n → Bool) (h : Fin n)
    (K : Matrix (Fin n) (Fin n) F) (σ : Option (Fin n × Fin n)) (i j : Fin n)
    (A : ArrayIn F) (s : State F) : Prop where
  ready : Ground R x color h K σ
  part : Outer (startHubs R x.1.1) color h i j
  join : Merge (startHubs R x.1.1) σ color (evalAt n x.1.1.1.2) x.1.1.2.1 K D.c h i j A s
  coil : Coiled x j s

theorem Side.active (a : Side R x color h K σ i j A s) :
    Merge rx σ color px az D.B D.c h i j A s :=
  a.join.visible a.ready.panel a.ready.handle a.part

theorem Side.solid (a : Side R x color h K σ i j A s) (b : Stacked R x P) : Solid A s := by
  apply a.active.solid a.ready.handle b.root.scene
  exact a.coil.scaled (R:=R) (i:=i) ⟨a.part.left,a.part.right,a.part.diff,a.part.only⟩ b
    a.ready.tight (a.ready.depths i) a.join.one a.join.two

theorem Side.predict (a : Side R x color h K σ i j A s) (v : Fire w color h) :
    (w.guide.point i = h ↔ (mode A s).1 = 3) ∧
    (w.guide.point i ≠ h → SoloPair w.guide color h i j (mode A s)) := by
  have q := a.ready.handle
  have z := w.state.root.scene
  obtain ⟨u,r⟩ := a.active.predict q z (q.pinned v.core z v.pin) a.part
  refine ⟨u.trans (NR15.Solo.choose A s).out.symm,?_⟩
  intro e
  obtain ⟨m,p,k⟩ := r e
  rwa [← p.unique (NR15.Solo.choose A s)]

theorem Side.free (a : Side R x color h K σ i j A s) (z : Stacked R x P) :
    (mode A s).1 = 3 ↔ ¬Free rx color h (flash σ D.B D.c px h) i j := by
  rw [(NR15.Solo.choose A s).out,a.active.room a.ready.handle z.root.scene]

theorem Side.legal (a : Side R x color h K σ i j A s) (v : Fire w color h)
    (e : w.guide.point i ≠ h) : Legal A s (mode A s) d ∧
      (NR15.Solo.Event A s (mode A s) d → alarm w) := by
  have b := (a.predict v).2 e
  have r := twice b
  exact b.legal a.active a.ready.handle w.state.root.scene (shield w)
    (a.solid w.state) w.pos (r.limit a.coil) (fun y => open_alarm ((r.due a.coil).mpr y))

theorem Side.next (a : Side R x color h K σ i j A s) (v : Fire w color h)
    (e : w.guide.point i ≠ h) (z : Ground ry (hopBack x) color h (twist M K) σ) :
    Side ry (hopBack x) color h (twist M K) σ i j A (step s (mode A s) d) := by
  have b := twice ((a.predict v).2 e)
  have l := a.ready.tight
  have y := b.outer l v e a.part
  refine ⟨z,⟨⟨y.left,y.right,y.diff,y.only⟩,y.fst,y.snd,y.other⟩,?_,b.coiled l a.coil⟩
  rw [source_next w]
  have q := v.shift a.ready.handle l
  have q' : Shifted rx sy σ color h px py M d :=
    ⟨q.same,q.keep,q.boss,q.wage,q.lower,q.slide⟩
  exact a.join.advance (a.ready.zero w.state) q' (b.link l a.coil)

end NR15.Chamber
