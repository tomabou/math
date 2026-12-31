import NR53.ShellFlow
import NR53.ShellTrack

/-! The upper step uses the cached lower contact one grade below the grade of its row ports. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Shell
open Reel NR53.Topology UMP.Shell UMP.Shell.Chain UMP.Shell.Chain.Probe
open UMP.Shell.Chain.Probe.Sweep UMP.Shell.TreeTransfer
variable {F X : Type} [Field F] [DecidableEq F] {m p k n h f : ℕ}
namespace Scene
variable (s : Scene F)

section

def high (n : ℕ) := s.h+1+n
def riseAt (n : ℕ) := 2*s.h+1-(s.high n)
def index (n : ℕ) := 2*s.h+1-(s.high n+1)-s.p

def switches (n : ℕ) : Transfer.Switch :=
  (tab 0 s.size (fun i => s.key (twin s.m i)),
   tab false s.size (fun i => decide (s.grade i = s.high n+1) &&
     decide (s.grade (twin s.m i) = s.riseAt n)),
   tab false s.size (fun i => (lane (s.contacts (s.index n)) (s.key i)).1))

omit [DecidableEq F] in
theorem address (i : s.V) : addr i < s.size := by
  rcases i with i|i|(_|_) <;> simp [addr,size] <;> omega

theorem flags (n : ℕ) (x : s.V) :
    (s.switches n).1 (addr x) = s.port (swap x) ∧
    ((s.switches n).2.1 (addr x) = true ↔
      s.a x = s.high n+1 ∧ s.a (swap x) = s.riseAt n) ∧
    (s.switches n).2.2 (addr x) = s.activeAt (s.high n+1) x := by
  simp only [switches,tab_in _ _ (s.address x),twin_eq,s.levels,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨rfl,True.intro,rfl⟩

def model (n : ℕ) : Transfer.Pattern F where
  c := s.cols
  flags := s.switches n
  grid := s.grid
  pairs := s.band (s.riseAt n)
  unique := s.unique.filter _
  full := by
    intro i j h e
    change (s.switches n).2.1 (addr i) = true at h
    have eq := (s.flags n i).1
    change s.grid ((s.switches n).1 (addr i)) (s.port j) ≠ 0 at e
    erw [eq,s.token (swap i) j] at e
    change ((s.switches n).1 (addr i),s.port j) ∈ _
    rw [eq]
    exact s.cell (((s.flags n i).2.1.mp h).2) e

theorem profile (n : ℕ) : (s.model n).panel = panel s.M s.a s.h (s.high n) := by
  funext i j
  change (if (s.switches n).2.1 (addr i) then
    s.grid ((s.switches n).1 (addr i)) (s.port j) else 0) = _
  simp only [(s.flags n i).1,(s.flags n i).2.1,panel,riseAt]
  split
  · exact s.token _ _
  · rfl

theorem color (n : ℕ) (h : s.p ≤ 2*s.h+1-(s.high n+1)) :
    (s.model n).color = marks s.M s.a s.h s.p (s.high n+1) := by
  funext i u
  change (if (s.switches n).2.2 (addr i) then (1:F) else 0) = _
  rw [(s.flags n i).2.2,s.active_eq h]
  rfl

end

/-! A single transition function works for every requested upper grade. Changing the grade of the zero test row leaves the physical panels unchanged. -/
section

def step : Next s.m := fun n l => (l.length,(s.model n).boundSize,(s.model n).out l)

structure Context (a : s.V → ℕ) (f : ℕ) : Prop where
  lay : Layout a swap (anchor _) (test _) s.h s.p f
  tight : Complementary (2*s.h+1) a s.M
  agree : ∀ x, x ≠ test _ → s.a x = a x
  high : s.h < f

variable {s} {a : s.V → ℕ}

omit [DecidableEq F] in
theorem Context.le (c : s.Context a f) : a (test _) ≤ s.h := by
  rw [c.lay.probe]
  have h := c.high
  omega

omit [DecidableEq F] in
theorem Context.center (c : s.Context a f) :
    Sweep.center s.a s.h = Sweep.center a s.h :=
  same_center c.agree s.endAt c.le

theorem Context.panel (c : s.Context a f) (n : ℕ) :
    (s.model n).panel = Sweep.panel s.M a s.h (s.high n) :=
  (s.profile n).trans (same_panel c.agree s.endAt c.le (by unfold Scene.high;omega))

theorem Context.mark (c : s.Context a f) (n : ℕ) (e : s.high n+1 ≤ f) :
    (s.model n).color = marks s.M a s.h s.p (s.high n+1) := by
  have b := c.lay.cap
  have p := c.lay.ph
  rw [s.color n (by omega)]
  funext i j
  rw [marks,marks,active,active,same_rows c.agree s.row s.col]

set_option maxHeartbeats 800000 in
theorem Context.valid (c : s.Context a f) :
    ValidSteps s.M a s.h s.p f s.step := by
  intro n b l prior
  have h : s.h < s.high n := by unfold Scene.high;omega
  have k : s.high n + 1 ≤ f := b
  have z := (s.model n).ok_step (l := l) (c.panel n) (c.mark n k) prior
    (fun _ _ e => tails_symm e) (aligned c.lay c.tight h k)
  rw [show s.h+1+n = s.high n from rfl,advance_iff c.tight h (k.trans (c.lay.cap.trans (Nat.sub_le _ _)))]
  refine ⟨z.1,?_⟩
  intro e m
  obtain ⟨edge,nz⟩ := z.2 e m
  refine ⟨edge,?_⟩
  rw [Sweep.panel,Sweep.panel] at nz
  split_ifs at nz
  · exact nz
  · exact (nz (show _ * (0:F) - _ * (0:F) = 0 from by simp)).elim
  all_goals exact (nz (show (0:F) * _ - (0:F) * _ = 0 from by simp)).elim

end

end Scene

end NR53.Shell
