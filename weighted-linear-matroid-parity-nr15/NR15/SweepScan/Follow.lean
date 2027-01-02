import NR15.SweepScan.Window

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

def forth (c : Window) : Window := (c.1,here c+1,c.2.2)
def delete (c : Window) : Window := (c.1,c.2.1,Jump.cut c.2.2 c.2.1)
def leap (x : Front.Data F) (σ : Mem ℕ) (c : Window) : Window :=
  (c.1,Jump.jumps (keep x σ) x.1.1 (here c+1),c.2.2)

namespace At
variable (p : At seed x h σ a c)
include p

theorem regular (q : here c < x.1.1) (u : desk seed x c.1 (here c+1) = d)
    (b : remaining (keep x σ) d = remaining (keep x σ) a) :
    At seed x h σ d (forth c) ∧ here c < here (forth c) := by
  have f := p.valid.1.after p.valid.2 q
  refine ⟨⟨p.good,p.fit,p.running,?_,?_⟩,f.1⟩
  · unfold like
    rw [b]
    exact ⟨p.valid.1,p.valid.1.advance p.valid.2 q⟩
  exact jumps (K:=keep x σ) (by rw [b]; exact f) u

theorem take_out (q : here c < x.1.1) (u : desk seed x c.1 (here c+1) = d)
    (y : keep x σ (here c) = false)
    (b : remaining (keep x σ) d = Jump.drop (remaining (keep x σ) a) (here c)) :
    At seed x h σ d (delete c) ∧ here c < here (delete c) := by
  have f := Jump.CacheDrop p.valid.1 p.valid.2 q y
  have b₀ : like x σ d (delete c) := by
    unfold like
    rw [b]
    exact ⟨p.valid.1.cut p.valid.2 q y,f.1⟩
  refine ⟨⟨p.good,p.fit,p.running,b₀,?_⟩,f.2⟩
  change desk seed x c.1 (Jump.cut c.2.2 c.2.1 c.2.1) = d
  rw [Jump.cut,store_same]
  have r := p.valid.1.after p.valid.2 q
  apply jumps (K:=keep x σ) _ u
  refine ⟨r.1,r.2.1,?_,?_⟩
  · rw [b]
    exact (p.valid.1.follow p.valid.2 q).2.2.1
  intro k l t
  rw [b,Jump.drop,store_other _ _ (Nat.ne_of_gt l)]
  exact r.2.2.2 k l t
end At


end NR15.Rake
