import GMP.Panels.SweepCommit

/-!
# Ordinary and short scalar sweeps with the same commitment backend
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Dispatch Stack

variable {S X R : Type} {n : ℕ} {D : Service S} {G : Controller D X R n}

def ordinaryTrial (D : Service S) (E : Staged S) := standard (backend E D)

def shortTrial (D : Service S) (E : Staged S) (H : Short.Tools S) :=
  Short.routine (backend E D) (Frame.tools Aux H) (Frame.query Aux (Short.inspector D H))

namespace Controller

def Ordinary (G : Controller D X R n) : Prop :=
  ∀ x, G.good x → Supports D (G.virtual x) (G.catalog x)

def ShortAccess (G : Controller D X R n) (H : Short.Tools S) : Prop :=
  ∀ x, G.good x → ∃ L : Short.Guide (G.virtual x),
    ∃ P : Short.Protocol L (G.catalog x) H (Short.inspector D H),
      (P.unit+13)*(G.height+1) ≤ (G.catalog x).price

theorem System.ordinary (A : System G) (access : G.Ordinary) :
    G.arena.Runs (ordinaryTrial D G.entry) := by
  apply Arena.Law.runs
  exact ⟨fun x good => Frame.supports (G.seed x.1) (G.indexed x) (G.credit x)
    (access x.1 good),
    fun x good => A.rate x.1 good,fun x good => A.roots x.1 good,
    fun _ _ _ step => A.persists step,A.commit⟩

theorem System.short {H : Short.Tools S} (A : System G) (access : G.ShortAccess H) :
    G.arena.Runs (shortTrial D G.entry H) := by
  apply Short.Law.runs
  refine ⟨?_,fun x good => A.rate x.1 good,fun x good => A.roots x.1 good,
    fun _ _ _ step => A.persists step,A.commit⟩
  intro x good
  obtain ⟨L,P,bound⟩ := access x.1 good
  exact ⟨L,Frame.protocol (G.seed x.1) (G.indexed x) (G.credit x) P,bound⟩

end Controller
end GMP.Panels.Commit
