import NR53.ViewEvents
import NR53.ViewRead

/-! The first and subsequent calls now run on the physical input type. Both results and fees come from the same code, including the copy of the pocket. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}

def Available (w : Look R x P) (ρ : Fin n → ℕ) (base : Mem ℕ) (s : Pocket F) :=
  ∀ v : Held.Frame F, w.Initialized ρ base (reloaded x n v s)

theorem beginning (c : Device F) (f : Formed n a) (p : Exhibit a 0 x) :
    ∃ b k, Returns c.input a b k ∧
      (∀ l, w.Available (initialOrder x) l b) ∧
      k ≤ c.u + c.A*(a.1.2+1)*(c.C*((n+1)*(x.1.1.1.1.1.2+1))+(n+1)) := by
  obtain ⟨⟨z,t⟩,⟨h,q,b⟩,_⟩ := c.uniform w
  change Returns c.seed _ z t at h
  rw [← exhibit_initial f p] at h
  obtain ⟨l,rl,bl⟩ := c.start (n:=n) h
  have r : Returns c.first (firstArgs a) (saveFour n z) l := by
    change Returns c.first (((firstArgs a).1.1,a.1.2),a.1.1) _ _
    rw [f.dim];exact rl
  obtain ⟨k,rk,bk⟩ := c.feed r
  exact ⟨_,k,rk,fun l => w.resumed (q l),bk.trans (Nat.add_le_add_left
    (bl.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right b _))) _)⟩

theorem given_input (f : Formed n a) (h : x.1.1.1.1.1.1 = n)
    (p : Plays a i x (d::ds)) (v : Held.Frame F)
    (r : Returns c.g.step (shortInput x n a.2.1.2 d (reloaded x n v s)) z t) :
    ∃ k, Returns c.action ((a,i),s) (saveFour n z) k ∧
      k ≤ c.u + c.B*(a.1.2+1)*(t+(n+1)) := by
  obtain ⟨b,e⟩ := popped_eq f h p s
  rw [← e v] at r
  let y := stepArgs ((a,i),s)
  obtain ⟨l,rl,bl⟩ := c.next (a:=y.1.1) (r:=a.1.2) b r
  have t₀ : Returns c.step (stepArgs ((a,i),s)) (saveFour n z) l := by
    change Returns c.step ((y.1.1,a.1.2),a.1.1) _ _
    rw [f.dim];exact rl
  obtain ⟨k,rk,bk⟩ := c.fetch t₀
  exact ⟨k,rk,bk.trans (Nat.add_le_add_left bl _)⟩

end NR53.Front.Look
