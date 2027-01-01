import UEntry
import InputFields

/-!
# Uniform guarantees over an arbitrary field

With a supplied grid, embed the input in F(t). An embedding preserves
both branches of every test. Thus the program on the original tape
already gives the same answer with exactly the same operation count.

Without a grid, use a genuine extra indeterminate. The working-field
calculation is implemented by coefficient arrays over the input field.
The output uses just the three labels for 1, t and t².
-/
set_option autoImplicit false
namespace SymbolicRank.Uniform
open Edmonds
variable {m n p : ℕ} {F : Type} [Field F]

namespace Tape

theorem imageVal {I : Type} [Ix I] (d : I → F) (i : I) :
    ((Tape.init d).map (constants F)).Val (address i) (constants F (d i)) 1 := by
  refine ⟨(valid_map _ _ _).mpr (init_valid d i),?_,constants_ht _ _⟩
  rw [read_map,init_read]

end Tape

namespace Checks

theorem suppliedUp [DecidableEq (Aux F)] (u : Input m n p F) (r : u.rankTwo)
    (g : Fin (gridSize m) → F) (ig : Function.Injective g) :
    Checks ((Tape.init (fullData (u,g))).map (constants F)) (Job.supplied m n p)
      (fastBound m n p) (workHeight (size m n p) 1 1)
      (fun _ c => c.Valid u.A u.B (firstThree g)) := by
  letI := infiniteAux F
  let f := constants F
  let d := fullData (u,g)
  let V := fun i => address (I := ExtendedCells m n p) (.inl i)
  let G := fun j => address (I := ExtendedCells m n p) (.inr j)
  have hd : ((Tape.init d).map f).Vec V (u.map f).data 1 := by
    rintro ⟨(_|k),i,j⟩
    · exact Tape.imageVal d (.inl (none,i,j))
    · exact Tape.imageVal d (.inl (some k,i,j))
  have hg : ((Tape.init d).map f).Vec G (f ∘ g) 1 := fun i => Tape.imageVal d (.inr i)
  refine ((solve hd (r.map f) hg (f.injective.comp ig)).mono
    ((Nat.le_add_left _ _).trans (fast_ok m n p)) le_rfl).map ?_
  exact fun _ _ _ ok => Certificate.Valid.descend f ok

theorem auxiliary [DecidableEq (Aux F)] (u : Input m n p F) (r : u.rankTwo) :
    Checks (((Tape.init u.data).map (constants F)).push (auxGen F))
      (Job.auxiliary m n p) (fastBound m n p) (degreeBound (size m n p))
      (fun _ c => u.validOverAux c) := by
  letI := infiniteAux F
  let f := constants F
  let s := (Tape.init u.data).map f
  have hd : s.Vec address (u.map f).data 1 := by
    rintro ⟨(_|k),i,j⟩
    · exact Tape.imageVal u.data (none,i,j)
    · exact Tape.imageVal u.data (some k,i,j)
  have hgen : (s.push (auxGen F)).Val (.cell (nCells m n p)) (auxGen F) 1 := by
    have eq : s.next = .cell (nCells m n p) := by
      rw [Tape.next,Tape.size_map,Tape.init_size,nCells_eq]
    rw [← eq]
    exact s.last _ (auxGen_ht _)
  have bound := degreeBound_ok (m := m) (N := size m n p) (by unfold size; omega)
  unfold Job.auxiliary
  refine (powerGrid hgen (gridSize m)).bind' (d := solveFee m n p)
    (fast_ok m n p) (by omega) ?_
  intro t st G hg
  refine ((solve (hd.use ((s.le_push _).trans st)) (r.map f) hg (powers_injective F _)).mono
    le_rfl (by omega)).map ?_
  intro _ _ _ ok
  exact ⟨(comm_pencil u.A u.B f).symm.trans ok.1,ok.2⟩

end Checks

variable [DecidableEq F] [Height F]

theorem Job.flat_peak {α : Type} (j : Job α) (s : Tape F) (flat : ∀ x : F, ht x = 0) :
    (j.run s).peak = 0 := by
  induction j generalizing s with
  | ret => rfl
  | gate _ _ _ _ ih | test _ _ ih | advance _ ih =>
    simp only [run,Outcome.before,flat,ih,max_self]

theorem Checks.supplied (u : Input m n p F) (r : u.rankTwo)
    (g : Fin (gridSize m) → F) (ig : Function.Injective g)
    (flat : ∀ x : F, ht x = 0) :
    Checks (Tape.init (fullData (u,g))) (Job.supplied m n p) (fastBound m n p) 0
      (fun _ c => c.Valid u.A u.B (firstThree g)) := by
  classical
  have above := suppliedUp u r g ig
  obtain ⟨same,cost,safe,_⟩ :=
    (Job.supplied m n p).baseChange (Tape.init (fullData (u,g))) (constants F)
  refine ⟨safe.mp above.safe, cost.ge.trans above.cost, (Job.flat_peak _ _ flat).le,?_⟩
  rw [← same]
  exact above.post

theorem Checks.arbitrary (u : Input m n p F) (r : u.rankTwo)
    (flat : ∀ x : F, ht x = 0) :
    Checks (Tape.init u.data) (Job.arbitrary m n p) (generalBound m n p) 0
      (fun _ c => u.validOverAux c) := by
  classical
  have pos : 1 ≤ degreeBound (size m n p) :=
    Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))
  have h := runAux (Tape.init u.data) pos (auxiliary u r) flat
  rw [Tape.init_size,nCells_eq] at h
  exact h.mono (general_ok m n p) le_rfl

end SymbolicRank.Uniform
