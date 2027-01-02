import NR15.Tier.TfEvent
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

variable {k' : Fin n} {target : Prop}


structure Echo (w : Look R x P) (color : Fin n → Bool) (h : Fin n)
    (K : Matrix (Fin n) (Fin n) F) (σ : Option (Fin n × Fin n)) (target : Prop) : Prop where
  lit : Fire w color h
  ground : Ground R x color h K σ
  arm : ∀ k, k ≠ h → w.guide.point k = h →
    ∃ t u, Arm R x color h K σ k t u ∧ (Petal.signal u (t+elapsed x) → target)
  side : ∀ k, White R color k → w.guide.point k ≠ h →
    ∃ i j A s, (k = i ∨ k = j) ∧ Side R x color h K σ i j A s ∧
      (NR15.Solo.Event A s (mode A s) (elapsed x) → target)

theorem Side.point (a : Side R x color h K σ i j A s) (w : Look R x P)
    (e : k = i ∨ k = j) : w.guide.point k = w.guide.point i := by
  rcases e with rfl|rfl
  · rfl
  exact congrArg w.guide.pin a.part.right

theorem Echo.deplete (v : Echo w color h K σ target) (c : Clear w color h)
    (e : w.opening (w.parts.ofAxis k)) : target := by
  have y : w.guide.point k ≠ h := fun b => v.lit.safe b e
  obtain ⟨i,j,A,s,p,a,q⟩ := v.side _ (c.deplete _ e y) y
  rw [a.point w p] at y
  have b := twice ((a.predict v.lit).2 y)
  refine q (.inl ((b.due a.coil).mp ?_))
  rcases p with rfl|rfl
  · exact e
  rwa [b.edge] at e

theorem Echo.source (v : Echo w color h K σ target) (c : Clear w color h)
    (e : OnHead w k) : target := by
  have z : w.guide.velocity k ≤ 0 := by have := e.2.1;omega
  by_cases y : w.guide.point k = h
  · obtain ⟨l,r,_⟩ := v.lit.speed y z
    obtain ⟨t,u,b,p⟩ := v.arm _ l y
    apply p
    apply b.actual.source (b.delay v.lit y) w.pos v.ground.handle w.state.root.scene
      v.ground.mono v.lit.core v.lit.pin y l e.1
    have g := e.2.2
    rw [r] at g
    linarith
  obtain ⟨i,j,A,s,p,a,q⟩ := v.side _ (c.head _ e y) y
  rw [a.point w p] at y
  exact q (((a.predict v.lit).2 y).event a.active a.join.head p z e.1 e.2.2)

end NR15.Chamber
