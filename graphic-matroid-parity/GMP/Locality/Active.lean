import GMP.Locality.Checks
import GMP.Locality.Trials
import GMP.Locality.Selected

/-!
# Active tests, including the discarded masks

We instantiate both support conclusions at the actual stopping
tests. The successful-observation result permits any continuation.
The history result also covers unsuccessful observations.
-/

namespace GMP.Execution.Locality

open Ownership

namespace Prefix

def screenHit (x : GMP.Input) (z : Trace) : Prop := Screen.probe x = some z

private theorem checkedScreen {p : GraphicCode} (safe : Checked p) :
    Checked (Screen.compile p) := by
  refine .pipe Stops.size (.branch ?_ ?_ (.input ?_ safe))
  all_goals with_unfolding_all repeat' constructor

theorem screen : Law Screen.compile (fun _ => True) screenHit := by
  refine ⟨fun _ hp => checkedScreen hp,fun _ _ _ hit p => Screen.exact_run hit p,?_⟩
  intro p x _
  rw [Screen.execution]
  unfold screenHit Screen.probe Screen.observe
  generalize Screen.front.eval x = a
  rcases a with ⟨⟨⟨y,m⟩,flag⟩,events⟩
  cases flag
  · exact .inr ⟨y,by simp; omega⟩
  exact .inl rfl

theorem screen_stable {n : ℕ} {a : Array ℕ} {z : Trace}
    (h : Screen.probe (n,a) = some z) :
    Stable Screen.compile (fun _ => True) screenHit n a z :=
  observed screen trivial h

theorem screen_loads {n m : ℕ} (G : Instance (Fin n) (Fin m)) {z : Trace}
    (h : Screen.probe (GMP.encode G) = some z) :
    4*(GMP.decode m z.1).card ≤ z.2.count .load := by
  obtain ⟨s,paid,_,stay⟩ := screen_stable h
  refine le_trans (Keeps.card (keeps_of_output G _ s ?_)) paid
  intro H cells
  have len := (Endpoints.encode_valid G).1.trans (Endpoints.encode_valid H).1.symm
  have hit := (stay _ trivial len cells).1
  exact (Screen.probe_correct H hit).2.1.1

end Prefix

namespace Trials

theorem legal (L : ℕ) : ∀ q ∈ Shortcut.tests L, shape q := by
  intro q h
  simp only [Shortcut.tests,Shortcut.stages,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Stops.size
  · exact Stops.spanning false
  · exact Stops.spanning true
  exact Stops.enumeration L

theorem active (L n : ℕ) (a : Array ℕ) :
    ∃ s : Finset ℕ, s.card ≤ (Shortcut.probe (Shortcut.tests L) (n,a)).2.count .load ∧
      (∀ i ∈ s, i < a.size) ∧
      ∀ b : Array ℕ, a.size = b.size → (∀ i ∈ s, a[i]? = b[i]?) →
        history (Shortcut.tests L) (n,a) = history (Shortcut.tests L) (n,b) := by
  rw [← trace]
  exact supported (legal L) n a

end Trials

end GMP.Execution.Locality
