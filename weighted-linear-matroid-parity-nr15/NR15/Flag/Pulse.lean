import NR15.Flag.CoastCharge
import NR15.Flag.RayPath
import NR15.Flag.RotorRun
/-! One chronological certificate for both flag traversals and
physical pivot increments. The witness never appears in program
memory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Pulse
open NR53 NR15.Run NR15.Flag.Ordered Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t u v a b r : ℕ}

abbrev Event (F : Type) := (ℤ × ℤ) × Rotor.Frame F × Rotor.Frame F

def reel (d : Event F) (c : Bool) := if c then d.2.2 else d.2.1

structure Beacon where
  pivot : ℤ
  price : ℤ
  arm : ℕ → Marks.Spot

structure Advances (d : Event F) (x y : Beacon) (u : ℕ) : Prop where
  upper : d.1.2 = y.pivot
  motion : u = 0 → Price.Move x.pivot x.price y.pivot y.price d.1.1
  visible : ∀ c j, Script.marked (reel d c).1 j →
    Lane.Visible (reel d c).2.1.1 ((reel d c).2.1.2.1 j) (x.arm j) (y.arm j) u

def rule (d : Mem (Event F)) : Debt.Rule :=
  fun o n q => ∃ w : ℕ → Beacon, ∀ j < n, Advances (d (o+j)) (w j) (w (j+1)) (q (o+j))

variable {d e : Mem (Event F)} {q : Mem ℕ} {x y : Beacon}

theorem part (g : rule d o n q) : Debt.Good (rule d) o n q := by
  obtain ⟨w,t⟩ := g
  intro i j a b
  refine ⟨fun z => w (i-o+z),fun z l => ?_⟩
  have h := t (i-o+z) (by omega)
  rw [show o+(i-o+z) = i+z by omega,add_assoc (i-o) z] at h
  exact h

structure Echo (d e : Event F) : Prop where
  same : d.1 = e.1
  frame : ∀ c j, Script.marked (reel e c).1 j →
    Script.marked (reel d c).1 j ∧
    (reel d c).2.1.1.1 = (reel e c).2.1.1.1 ∧
    (reel d c).2.1.1.2.2 = (reel e c).2.1.1.2.2 ∧
    (reel d c).2.1.2.1 j = (reel e c).2.1.2.1 j

theorem Echo.transfer {d e : Event F} (a : Echo d e) (b : Advances d x y u) :
    Advances e x y u := by
  refine ⟨by rw [← a.same];exact b.upper,by rw [← a.same];exact b.motion,?_⟩
  intro c j m
  obtain ⟨t,h,l,k⟩ := a.frame c j m
  exact Debt.repeat_visible h l k (b.visible c j t)

theorem transport (a : ∀ t < n, Echo (d (o+t)) (e (p+t))) :
    Debt.Map (rule d) (rule e) o p n := by
  rintro s l h q r y ⟨w,m⟩
  refine ⟨w,fun i b => ?_⟩
  rw [← y i b]
  have k := a (s+i) (by omega)
  rw [← add_assoc,← add_assoc] at k
  exact k.transfer (m i b)

theorem copies (a : ∀ t < n, d (o+t) = e (p+t)) :
    Debt.Map (rule d) (rule e) o p n := by
  apply transport
  intro t h
  rw [a _ h]
  exact ⟨rfl,fun _ _ p => ⟨p,rfl,rfl,rfl⟩⟩

end NR15.Flag.Aux.Pulse

