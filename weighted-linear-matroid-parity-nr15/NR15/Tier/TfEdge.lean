import NR15.Tier.TfListen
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


theorem Echo.black (v : Echo w color h K σ target) (c : Clear w color h)
    (e : OnEdge w k k') (r : color k = true) : target := by
  have m : w.guide.point k = h := by
    by_contra y
    have a := c.cross _ _ e y k rfl
    rw [r] at a
    contradiction
  have y : w.guide.point k' ≠ h := fun f => e.1 (m.trans f.symm)
  obtain ⟨l,z,b⟩ := v.lit.speed m e.speed
  have u := e.2.2.2
  rw [z] at u
  have q := v.ground.handle
  rcases q.alternate w.state.root.scene v.lit.core v.lit.pin (shield w) m b e.2.1 u with a|a
  · obtain ⟨i,j,A,s,p,f,t⟩ := v.side _ (c.cross _ _ e.flip y) y
    rw [f.point w p] at y
    have g := f.active.arm _ ⟨(v.lit.black r).mpr (v.lit.joined.mpr m),r,l⟩
    exact t (((f.predict v.lit).2 y).event f.active g p e.flip.speed a u)
  obtain ⟨t,_,f,r₀⟩ := v.arm _ l m
  exact r₀ (f.actual.reaches (f.delay v.lit m) w.pos q v.ground.graded a)

theorem Echo.edge (v : Echo w color h K σ target) (c : Clear w color h)
    (e : OnEdge w k k') : target := by
  have a := e.ne v.lit v.ground.graded
  cases b : color k
  · exact v.black c e.flip (Bool.eq_true_of_not_eq_false (fun r => a (b.trans r.symm)))
  exact v.black c e b

theorem Echo.heard (v : Echo w color h K σ target) (c : Clear w color h)
    (y : d < leftTime x) : target := by
  rcases w.event y with ⟨k,e⟩|⟨k,e⟩|⟨i,j,e⟩
  · exact v.deplete c (w.trigger y k e)
  · exact v.source c e
  exact v.edge c e

end NR15.Chamber
