import GMP.Hues.Cursors

/-!
# Preparing the private roster

The sparse table and sorted row numbers are kept. The frequencies and
endpoints are discarded after installing the cursor pairs.
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Near GMP.Near.Prefix

def deploy (z : Packed × Directory) : Run (Data × Roster) :=
  let y := install z.2
  ((z.1.1.1,z.1.1.2,z.1.2.2,y.1),y.2)

def prepare (a : Data) : Run (Data × Roster) := Cost.bind (layout a) deploy

theorem deploy_checked : Checked Bit deploy := by
  have mv : Move Bit (fun z : Packed × Directory =>
      ((z.1.1.1,z.1.1.2,z.1.2.2),z.2)) := by certify_cost
  have out : Move Bit (fun z : (Data × Sparse × Links) × Table =>
      (z.1.1,z.1.2.1,z.1.2.2,z.2)) := by certify_cost
  have call : Checked Bit install := .output checkedInstall .snd
  exact .output (.input mv (.frame call)) out

theorem prepare_checked : Checked Bit prepare := .pipe layout_checked deploy_checked

variable {N : ℕ} {a : Data} {s : Sparse} {r : Links} {d : Directory} {g : Array ℕ}

theorem Layout.ready (l : Layout a s g r d) (size : a.size = N) (u : Front (Fin N)) :
    Ready a u (s,r,(install d).1) :=
  ⟨g,d,size,l,fun z => (install_spec (l.listed u z) factor).1⟩

theorem Layout.bill (l : Layout a s g r d) :
    (install d).2 + bank (s,r,(install d).1) ≤ (14+2*factor)*(a.size+1) := by
  have fee := (installed d).2.2
  rw [l.spans.size] at fee
  simp only [bank,initial_total,l.mass]
  rw [Nat.add_mul,Nat.mul_add (2*factor),Nat.mul_one,Nat.mul_left_comm factor,Nat.mul_assoc 2 factor]
  omega

theorem prepare_bound : ∃ c, ∀ {N} (a : Data), a.size = N → ∀ u : Front (Fin N),
    let z := prepare a
    z.1.1 = a ∧ Ready a u z.1.2 ∧ z.2 + bank z.1.2 ≤ c*(N+1) := by
  obtain ⟨c,ok⟩ := layout_spec
  refine ⟨c+(14+2*factor)+1,?_⟩
  intro N a size u
  obtain ⟨s,g,r,d,eq,l,bill⟩ := ok a
  have fee := l.bill
  simp only [prepare,Cost.bind,eq,deploy]
  refine ⟨trivial,l.ready size u,?_⟩
  rw [← size,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

end GMP.Hues.Private
