import NR15.Wire.Route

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

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}


abbrev Spool (F : Type) := ℕ × Mem (Msg F)

def sender (F : Type) [Field F] [DecidableEq F] : UnitGear F (Spool F) :=
  ⟨fun _ => false,.bit false,fun a => (((a.1.1+1,a.1.2),0),a.1.2 a.1.1),fun _ => 0,
    Quick.fixed _ (by circuit),echo _ _ (WP.blank F),bill_echo _ _ _ fixed_blank⟩

def policy (F : Type) [Field F] (B : ℕ) : Meter F (Spool F) :=
  ⟨fun _ => True,fun _ => 0,fun _ => True,id,1,B,0⟩

def emit (F : Type) [Field F] [DecidableEq F] (B : ℕ) :=
  (sender F).step (policy F B) (WP.blank F)

theorem emit_sound (b : 0 < B) (r : 0 ≤ ρ) (k : (B:ℝ)+B ≤ K) :
    (sender F).Sound (policy F B) real (WP.blank F) (WP.blank F) 0 B K ρ := by
  have t : (1:ℝ) ≤ B := by exact_mod_cast b
  refine ⟨b,by linarith,r,t,⟨rfl,trivial,rfl,by simp [policy]⟩,fun _ _ => le_rfl,
    by simpa [policy],fun _ _ _ => rfl,?_,?_⟩
  · intro s _ x
    exact ⟨trivial,le_rfl,trivial,by simpa [sender,policy,pull]⟩
  intro s _ l _ m a h
  have u : (B:ℝ) ≤ a := by simpa [policy,Flow.load] using h
  exact display _ _ (t.trans u) u m

variable {out : Mem (Msg F)}

theorem play (e : Shows out l) (v : ∀ t ∈ l, real t = true) (B : ℕ) :
    Play (emit F B) real (0,out) [] l (l.length,out) l.length := by
  induction l using List.reverseRecOn with
  | nil => exact .done _
  | append_singleton l y ih =>
    have h := ih (fun i x => by rw [e _ (by simp;omega),List.getElem_append_left x])
      (fun t x => v _ (by simp [x]))
    have m : out l.length = y := by rw [e _ (by simp)];simp
    have g : emit F B (l.length,out) none y (l.length+1,out) 0 :=
      ⟨rfl,_,rfl,m⟩
    have u : Play (emit F B) real (l.length,out) [] [y] (l.length+1,out) 1 := by
      simpa [keep,v y (by simp)] using Play.spin g (Play.done (f:=real) _)
    simpa using h.append u

theorem complete {zEnd : Z} (h : Works sys 1 chan z r) (s : Socket sys 0 (sender F) (0,out))
    (b : 0 < sys.width) (t : 0 ≤ sys.drift) (d : (sys.width:ℝ) + sys.width ≤ sys.price)
    (x : Shows out l) (v : ∀ m ∈ l, real m = true)
    (w : chan (z,false,r) l (zEnd,true,r₁) i) (u : l.length+i ≤ n*sys.width)
    (o : 1 ≤ K) (y : (sys.size:ℝ) ≤ K)
    (k : finalFee sys.size (n+1) sys.width sys.price sys.drift ≤ K) :
    Executes (Flow.delivery (g.cmd (WP.blank F)) g.write g.need real (WP.blank F))
      onward ((sys.width,sys.size,n+1),starting sys.start,WP.blank F) (WP.done r₁) K := by
  have c : Covers sys 0 (emit F sys.width) (0,out) :=
    s.cover (e:=policy F sys.width) trivial (emit_sound b t d)
  have p : Works sys 0 _ _ r := h.prepend c
  have a : stage chan (emit F sys.width) (((0,out),z),false,r) []
      (((l.length,out),zEnd),true,r₁) (l.length+i) :=
    ⟨l,l.length,i,play x v _,w,rfl⟩
  exact Solves.whole p a ⟨rfl,rfl⟩ u o y k

theorem run (g : UnitGear F S) :
    Bill F (Executes (Flow.delivery (g.cmd (WP.blank F)) g.write g.need real (WP.blank F)) onward) :=
  pay_network (pay_delivery (g.command fixed_blank) g.ready fixed_real fixed_blank g.issue)
    fixed_onward

end Wire
end NR15.WP
