import GMP.Locality.Stopping
import GMP.Compact.Program
import GMP.Stable.Price

/-!
# Sharpness of the affine reduction bound

Take any positive number of disjoint two-edge paths, one per pair.
Even a very simple checked body is an optimal solver on these inputs.
The original graph and the simplified graph have equal dimensions.
-/

namespace GMP.Compact.Paths

open Finset Instance Reduction.ArrayCode

variable {m : ℕ}

def center (p : Fin m) : Fin (3*m) := ⟨3*p.val+1,by omega⟩
def leaf (e : Fin m × Bool) : Fin (3*m) :=
  ⟨3*e.1.val + if e.2 then 2 else 0,by split <;> omega⟩

def graph (m : ℕ) : Instance (Fin (3*m)) (Fin m) :=
  ⟨fun e => (center e.1,leaf e)⟩

theorem feasible (m : ℕ) : (graph m).Feasible univ := by
  intro T _ hT
  obtain ⟨e,he⟩ := hT
  have ne (p : Fin m) : center p ≠ leaf e := by
    intro same
    have bad := congrArg Fin.val same
    simp only [center,leaf] at bad
    split at bad <;> omega
  have inj (x : Fin m × Bool) : leaf x = leaf e ↔ x = e := by
    rcases x with ⟨p,b⟩
    rcases e with ⟨q,c⟩
    cases b <;> cases c <;> simp [leaf,Fin.ext_iff] <;> omega
  exact ⟨leaf e,by simp [degree,endsAt,graph,ne,inj,he]⟩

theorem kept (p : Fin m) : p ∈ (graph m).retained := by
  have h := feasible m
  refine ((graph m).mem_retained).mpr ⟨(graph m).usable_of_feasible h (mem_univ _),?_⟩
  exact (graph m).keys_injective h (mem_univ _) (mem_univ _) ((graph m).key_representative p)

theorem dimensions (m : ℕ) :
    (graph m).retained.card = m ∧ (graph m).active.card = 3*m := by
  have all : (graph m).active = univ := by
    apply eq_univ_of_forall
    intro v
    let i : Fin m := ⟨v.val/3,by omega⟩
    have h := kept i
    rcases show v.val % 3 = 0 ∨ v.val % 3 = 1 ∨ v.val % 3 = 2 by omega with h0|h1|h2
    · have eq : leaf (i,false) = v := Fin.ext (by simp [leaf,i]; omega)
      exact eq ▸ (graph m).active_right h false
    · have eq : center i = v := Fin.ext (by simp [center,i]; omega)
      exact eq ▸ (graph m).active_left h false
    · have eq : leaf (i,true) = v := Fin.ext (by simp [leaf,i]; omega)
      exact eq ▸ (graph m).active_right h true
  have r : (graph m).retained = univ := eq_univ_of_forall kept
  simp [r,all]

/-- Read the number of labels from the input and fill the mask.
This body is used only on the path family. -/
def chooseAll : Body := fun x =>
  Cost.bind (numPairs x.2) fun k => Cost.alloc k true

theorem checked : Cost.Checked (ZMod 2) chooseAll := by
  apply letChecked (p := fun x : GMP.Input => numPairs x.2)
    (q := fun _ k => Cost.alloc k true)
  · exact .input (.snd .arg) exprNumPairs
  exact .alloc .bit (.snd .arg) (.lit .bit true)

theorem body {n : ℕ} (H : Instance (Fin n) (Fin m)) :
    chooseAll (Reduction.ArrayCode.encode H) = (GMP.mask (univ : Finset (Fin m)),5+3*m) := by
  simp only [chooseAll,numPairs_encode,Cost.bind,Cost.alloc]
  apply Prod.ext
  · apply Array.ext
    · simp
    intro i hi _
    simp [GMP.mask]
  dsimp only
  omega

/-- The reduced graph has no discarded label. Every edge has a private
endpoint, so taking all the pairs is optimal. -/
theorem optimal (m : ℕ) :
    Correct (graph m).pack.reduced (chooseAll (GMP.encode (graph m).pack.reduced)) := by
  rw [GMP.encode,body]
  simp only [Correct,GMP.size_mask,GMP.decode_mask,true_and]
  exact ⟨((graph m).pack.feasible_iff _).mpr
    ((graph m).feasible_subset (feasible m) (subset_univ _)),fun _ _ => card_le_univ _⟩

theorem sharp (hm : 0 < m) :
    let G := graph m
    let r := outer chooseAll (GMP.encode G)
    Correct G r ∧ r.2 = 131 + 65*(3*m) + 636*m + (5+3*m) := by
  obtain ⟨k,a⟩ := dimensions m
  refine ⟨(measured (graph m) chooseAll (fun _ => optimal m)).1,?_⟩
  have same := (tight (graph m) chooseAll (fun _ => (optimal m).1)).2
  have q : (GMP.decode (graph m).retained.card
      (chooseAll (GMP.encode (graph m).pack.reduced)).1).card = m := by
    simp only [GMP.encode,body,GMP.decode_mask,card_univ,Fintype.card_fin,k]
  have t : term (graph m) chooseAll = 5+3*m := by
    simp only [term,body,k,hm.ne',ite_false]
  exact (same.mpr ⟨hm,a,k,q⟩).trans (by rw [t])

example : (outer chooseAll (GMP.encode (graph 2))).2 = 1804 := (sharp (m := 2) (by decide)).2

example : (outer chooseAll (GMP.encode (graph 0))).2 = 120 :=
  empty_cost _ _ (dimensions 0).1

open Execution

/-- A concrete scalar implementation of the all-pairs body. -/
def plan : Flat.Plan (ZMod 2) chooseAll := by
  apply Flat.bindPlan (p := fun x : GMP.Input => numPairs x.2)
    (q := fun _ k => Cost.alloc k true)
  · exact .input (.snd .arg) Flat.getNumPairs
  exact .alloc .bit (.snd .arg) (.lit .bit true)

private theorem attains {n m : ℕ} (G : Instance (Fin n) (Fin m))
    (p : GraphicCode) (r : Cost.Run Shortcut.Answer) (cost : ℕ)
    (eq : erase (p.eval (GMP.encode G)) = r) (ok : Correct G r ∧ r.2 = cost) :
    ∃! z : Log Shortcut.Answer, p.Executes (GMP.encode G) z ∧
      Correct G (erase z) ∧ z.2.length = cost := by
  subst r
  simp only [Code.executes_iff]
  exact ⟨_,⟨rfl,ok⟩,fun _ h => h.1.symm⟩

/-- The bound is sharp for event lists of a single explicit program. -/
theorem scalar_sharp {m : ℕ} (hm : 0 < m) :
    ∃! z : Log Shortcut.Answer, (wrapper plan.code).Executes (GMP.encode (graph m)) z ∧
      Correct (graph m) (erase z) ∧ z.2.length = 131 + 65*(3*m) + 636*m + (5+3*m) :=
  attains (graph m) (wrapper plan.code) (outer chooseAll (GMP.encode (graph m))) _
    ((wrapper_spec plan.code _).trans
      (congrArg (fun f => outer f (GMP.encode (graph m))) (funext plan.correct))) (sharp hm)


/-- Every disjoint two-edge path forces four scalar loads
before any second-stage test can run. -/
theorem path_loads (m : ℕ) :
    4*m ≤ (Screen.front.eval (GMP.encode (graph m))).2.count .load :=
  Execution.Locality.forest_loads _ (feasible m)

end GMP.Compact.Paths
