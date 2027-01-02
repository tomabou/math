import NR15.Wire.Glue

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

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {e : Meter F X} {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}


/-- A projection from an arbitrary common register type into the local
program. Neither the injection nor the prices are input data. -/
def Socket (sys : Net F S g) (k : ℕ) (a : UnitGear F X) (s : X) :=
  ∃ v : X → S, Gear.Plug a g v ∧ v s = sys.start k

theorem Socket.left {y : Y} (v : Socket sys k (Gear.mux a b) (true,s₀,y)) :
    Socket sys k a s₀ := by
  obtain ⟨f,t,e⟩ := v
  exact ⟨_,(Gear.Plug.left y).trans t,e⟩

theorem Socket.right {y : Y} (v : Socket sys k (Gear.mux a b) (false,s₀,y)) :
    Socket sys k b y := by
  obtain ⟨f,t,e⟩ := v
  exact ⟨_,(Gear.Plug.right s₀).trans t,e⟩

theorem Socket.cover (v : Socket sys k a s₀) (o : e.ok s₀)
    (t : a.Sound e real (WP.blank F) (WP.blank F) k sys.width sys.price sys.drift) :
    Covers sys k (a.step e (WP.blank F)) s₀ := by
  obtain ⟨_,p,h⟩ := v
  exact ⟨_,_,_,p,t,o,h,rfl⟩

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)

variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε}

structure Pricing (sys : Net F S g) (driver : Driver P) (J : Zone D X) (d : ℕ) (ε fee : ℝ) :
    Prop where
  pos : 0 < sys.width
  mem : ∀ c, Plan ε d sys.width driver.1 (params J c) fee sys.drift
  mark : ∀ c, (waitMax (params J c):ℝ)*sys.drift + sys.width + fee ≤ sys.price
  recv : (sys.width:ℝ) + sys.width ≤ sys.price

structure Channels (sys : Net F S g) (k : ℕ) (core : Kernel F P)
    (driver : Driver P) (J : Zone D X) (clk : Mode) (d : ℕ) (slack : 0 < ε) : Prop where
  one : Socket sys k (core.gear d slack) (marked J driver clk ∅)
  two : Socket sys (k+1) (pageGear F) (filled J clk ∅)

theorem Works.bind (w : Works sys (k+2) chan z r) (c : Channels sys k core driver J clk d slack)
    (e : Pricing sys driver J d ε fee) (p : 0 < k) :
    Works sys k (channel J driver (core.loader driver (params J clk)) clk chan) (∅,z) r := by
  have s := Batch.page_sound (F:=F) e.pos (Nat.succ_pos k) (e.mem clk).positive e.recv
  have a : Works sys (k+1) _ _ r := w.prepend (c.two.cover trivial s)
  rw [Batch.page_step] at a
  have v := core.sound (n:=k) (e.mem clk) e.pos p (e.mark clk)
  have b : Works sys k _ _ r := a.prepend (c.one.cover (e:=core.setting driver (params J clk) fee sys.drift) ⟨rfl,rfl⟩ v)
  rw [Kernel.step] at b
  intro xs m i j u l t path hr ans
  exact b (v:=Batch.install J driver clk u) path hr ans

end Wire
end NR15.WP
