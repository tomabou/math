import RBuild
import RSim
import RAux

/-! # Bootstrapping and running the auxiliary-field interpreter

Each input cell becomes a constant coefficient block. One further
write appends the generator. The simulator gets the resulting array
with its exact length, so that every later address agrees with the
address in the virtual run.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

variable {E : Type} {γ : Env E} {b n : E → ℕ}

def Reads.toArray {X : E → Type} {R : ∀ w, Image (X w)}
    {v : ∀ w, Vector (X w) (n w)} (hv : Reads γ (fun w => buffer (R w) (v w))) :
    Reads γ (fun w => array (R w) (v w).toArray) := by
  refine hv.weaken ?_
  intro w d h
  exact ⟨h.1.trans (v w).size_toArray.symm,
    fun j hj => h.2 ⟨j,by simpa using hj⟩⟩

def Makes.initSim (hb : Num γ b) (hn : Num γ n) :
    Makes γ (fun w => Job.initSim (b w) (n w)) (fun w => array (reprAux (b w))) := by
  unfold Job.initSim
  refine (Makes.build (R := fun w => reprAux (b w))
    (f := fun w i => Job.ret (Representation.constant (b w) (.cell i.val))) hn ?_).bind ?_
  · intro D δ σ s i hi
    exact Makes.pure (Reads.constantAux hi.cell (hb.sub s))
  · intro D δ σ s xs hxs
    refine (Makes.save hxs (Reads.genAux (hb.sub s))).bind ?_
    intro T τ ρ _ ys hys
    exact Makes.pure hys.toArray

/-- A single finite command works for every input length and degree bound. -/
def Makes.runAux {X : E → Type} {p : ∀ w, Job (X w)} {R : ∀ w, Image (X w)}
    (h : Makes γ p R) (hb : Num γ b) (hn : Num γ n) :
    Makes γ (fun w => Job.runAux (b w) (n w) (p w)) R :=
  h.runAuxOfInit auxiliaryOps hb (Makes.initSim hb hn)

end SymbolicRank.Indexed
