import WLMI.Circuits.Slots

/-! # Input-dependent costs of a tabulation and a traversal -/
noncomputable section
namespace WLMI.Model.Meter
open Finset
variable {K X Y Z U : Type} [Field K] [DecidableEq K] {a b c n : ℕ}

def tabulate {f : X → Fin n → Y} {t : X × Fin n → ℕ}
    (p : Meter K (fun z : X × Fin n => f z.1 z.2) t) :
    Meter K f (fun x => 1 + ∑ i, (t (x,i)+3)) := by
  refine ⟨.table n p.program,fun x => ?_⟩
  rw [Cmd.run]
  exact ⟨funext fun i => (p.spec (x,i)).1,
    Nat.add_le_add_left (sum_le_sum fun i _ => Nat.add_le_add_right (p.spec (x,i)).2 3) 1⟩

def traverse {l : X → List U} {init : X → Y} {h : X → U → Y → Y}
    (s : Build K l a) (p : Build K init b)
    (q : Build K (fun z : X × U × List U × Y => h z.1 z.2.1 z.2.2.2) c) :
    Meter K (fun x => (l x).foldl (fun y u => h x u y) (init x))
      (fun x => a+b+1+((l x).length*(c+3)+1)) := by
  refine ⟨.unwind s.program p.program q.program,fun x => ?_⟩
  have hx := unwind_spec (d := fun u us y => q.program.run (x,u,us,y))
    (h := fun u _ y => h x u y) (a := c) (fun u us y => q.spec (x,u,us,y))
    (f := fun us y => us.foldl (fun y u => h x u y) y)
    (fun _ => rfl) (fun _ _ _ => rfl) (l x) (init x)
  simp only [Cmd.run,addCost,(p.spec x).1,(s.spec x).1]
  exact ⟨hx.1,Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (s.spec x).2 (p.spec x).2) _) hx.2⟩

variable {f g : X → Y} {t : X → ℕ}

def stopped (p : Meter K f t) (fuel : ℕ) (g : X → Y) (x : X) :=
  if (p.program.run x).2 ≤ fuel then f x else g x

def cap (p : Meter K f t) (fuel : ℕ) (q : Build K g a) :
    Build K (p.stopped fuel g) (5+3*fuel+2+max a 2) := by
  refine ⟨.option (.alarm fuel p.program) q.program (.atom .snd),fun x => ?_⟩
  simp only [Cmd.run,addCost,(p.spec x).1,Atom.ticks,stopped]
  have ht := Nat.min_le_right (p.program.run x).2 fuel
  by_cases e : (p.program.run x).2 ≤ fuel <;> simp only [e,↓reduceIte]
  · exact ⟨trivial,by omega⟩
  · exact ⟨(q.spec x).1,by have := (q.spec x).2; omega⟩

theorem before (p : Meter K f t) (fuel : ℕ) (g : X → Y) (x : X) (h : t x ≤ fuel) :
    p.stopped fuel g x = f x := ite_eq_left ((p.spec x).2.trans h)

mirror_code WLMI.Model.Meter.tabulate
mirror_code WLMI.Model.Meter.traverse
mirror_code WLMI.Model.Meter.cap

end WLMI.Model.Meter
