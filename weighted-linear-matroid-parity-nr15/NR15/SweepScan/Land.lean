import NR15.SweepScan.Reserve

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

def land (x : Front.Data F) (σ : Mem ℕ) (a : Desk F) (c : Window) : Window :=
  if keep x σ (here c) then forth c else
    if eligible x a (here c) then delete c else
      if warm x a (here c) then forth c else leap x σ c

def idle (x : Front.Data F) (σ : Mem ℕ) (a : Desk F) (c : Window) : ℕ :=
  if here c < x.1.1 ∧ keep x σ (here c) = false ∧ eligible x a (here c) = false then 1 else 0

theorem idle_le (x : Front.Data F) (σ : Mem ℕ) (a : Desk F) (c : Window) :
    idle x σ a c ≤ 1 := by unfold idle; split <;> omega

theorem lands (x : Front.Data F) (σ : Mem ℕ) (a : Desk F) (c : Window) :
    (land x σ a c).1 = c.1 := by unfold land; split_ifs <;> rfl

namespace At
variable (p : At seed x h σ a c)
include p

theorem advance (b : here c < x.1.1) :
    let d := spent x c.1 (here c) a
    let e := land x σ a c
    At seed x h σ d e ∧ here c < here e ∧
      (keep x σ (here c) = false → eligible x a (here c) = false → idle x σ d e = 0) := by
  dsimp only
  unfold land
  cases f : keep x σ (here c) with
  | true =>
    rw [ite_eq_left rfl]
    have t := p.regular b (p.front b) (keep_next f)
    exact ⟨t.1,t.2,fun u => by contradiction⟩
  | false =>
    rw [ite_eq_right (by decide)]
    cases w : eligible x a (here c) with
    | true =>
      rw [ite_eq_left rfl]
      have t := p.take_out b (p.front b) f (drop_next f w)
      exact ⟨t.1,t.2,fun _ u => by contradiction⟩
    | false =>
      rw [ite_eq_right (by decide)]
      have y : spent x c.1 (here c) a = a := by simp [spent,visit,burn,point,w]
      rw [y]
      cases t : warm x a (here c) with
      | true =>
        rw [ite_eq_left rfl]
        have j := p.regular b ((p.front b).trans y) rfl
        refine ⟨j.1,j.2,fun _ _ => ite_eq_right ?_⟩
        rintro ⟨_,l,q⟩
        have g := only_once p.fit f l p.jump.2.2.1 j.1.jump.2.2.1 j.2 w t
        simp [q] at g
      | false =>
        rw [ite_eq_right (by decide)]
        obtain ⟨g,l,t⟩ := p.by_gate b f t
        exact ⟨g,l,fun _ _ => ite_eq_right fun j => by
          have := t.resolve_left j.1.ne; simp [this] at j⟩

end At


end NR15.Rake
