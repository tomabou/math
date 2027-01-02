import NR15.Load.Gear
import NR15.Run.Mux
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire


abbrev UnitGear (F S : Type) [Field F] [DecidableEq F] := Gear F S (Msg F) (Msg F)
abbrev Meter (F S : Type) := Setting S (Msg F) (Msg F)

structure Net (F S : Type) [Field F] [DecidableEq F] (g : UnitGear F S) where
  size : ℕ
  width : ℕ
  price : ℝ
  drift : ℝ
  start : Mem S

variable {g : UnitGear F S} {a : UnitGear F X} {v : X → S}
  {e : Meter F X} {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

def Works (sys : Net F S g) (k : ℕ) (ch : Channel F Z) (z : Z) (r : Reply F) :=
  Solves (g.cmd (WP.blank F)) g.write g.need real onward (WP.blank F) (WP.blank F)
    sys.price sys.drift sys.width sys.start k sys.size ch (z,false,r) answerAt

def Covers (sys : Net F S g) (k : ℕ) (st : Act X (Msg F)) (s : X) : Prop :=
  ∃ (a : UnitGear F X) (e : Meter F X) (v : X → S), Gear.Plug a g v ∧
    a.Sound e real (WP.blank F) (WP.blank F) k sys.width sys.price sys.drift ∧
    e.ok s ∧ v s = sys.start k ∧ a.step e (WP.blank F) = st

theorem Works.view (w : Works sys k chan z r) (f : W → Z) (u : W) (h : f u = z) :
    Works sys k (chan.view (fun a : W × Hub F => (f a.1,a.2))) u r :=
  Solves.view w _ (u,false,r) (by rw [←h])

theorem Works.prepend (w : Works sys (k+1) chan z r) (q : Covers sys k st s₀) :
    Works sys k (stage chan st) (s₀,z) r := by
  obtain ⟨a,e,v,pay,u,y,h,rfl⟩ := q
  intro xs m i j v₁ l t path hr ans
  obtain ⟨ys,i₀,i₁,p,w',rfl⟩ := hr
  have low := pay.sound u
  have ok : (Gear.enlarge e v).ok (sys.start k) := ⟨s₀,y,h⟩
  have pi := pay.play p
  change Play _ real (v s₀) xs ys _ i₀ at pi
  rw [h] at pi
  intro cap
  exact w (path.stage low.engine ok pi) w' ans (by rwa [add_assoc])

theorem source_done (p : Source.Params) (B : ℕ) (r : Reply F) :
    Source.act F p B (p,true,r) none (WP.done r) (p,true,r) 0 := by
  exact ⟨rfl,WP.done r,rfl,rfl⟩

theorem source (size : sys.size = k+1)
    (q : Covers sys k (Source.act F conf B) (conf,false,r)) :
    Works sys k (transducer F conf B) () r := by
  obtain ⟨a,e,v,pay,u,y,h,eq⟩ := q
  intro xs m i j v₁ l t path hr ans
  have low := pay.sound u
  have ok : (Gear.enlarge e v).ok (sys.start k) := ⟨_,y,h⟩
  change Play (Source.act F conf B) real (conf,false,r) xs [] (conf,v₁.2) j at hr
  have g₀ : ∀ m : Msg F, real m = false → onward m = true := by
    intro m h; have t : op m = 0 := by simpa [real] using h
    rw [onward,t];rfl
  rw [←eq] at hr
  have pi := pay.play hr
  rw [h] at pi
  obtain ⟨x,y⟩ := ans
  have d : a.step e (WP.blank F) (conf,v₁.2) none m (conf,v₁.2) 0 := by
    rw [eq,←y,show v₁.2 = (true,v₁.2.2) from Prod.ext x rfl]
    exact source_done _ _ _
  intro cap one num cost
  rw [size] at num cost ⊢
  exact Solves.last low.engine ok g₀ path pi ⟨pay.step d,by rw [←y];rfl⟩ cap one num cost

end Wire
end NR15.WP
