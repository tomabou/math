import NR53.BranchPorts

/-! Arbitrary certified entry points into a closed program. One uniform piece of code handles all initial requests and any sufficiently large depth bound. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Branch
open Finset
variable {X Y F : Type} [Field F] [DecidableEq F] {I : Type*}

variable {A B : Type} {z : Y} {r : I → Request X Y}

theorem System.atRoots (s : System F z (Set.range r) r)
    (blank : Fixed F (fun _ : X => z)) {J : Type*} (f : J → I) (fuel : J → ℕ)
    (h : ∀ j, (r (f j)).height < fuel j) :
    Paid F (fun j => ((r (f j)).arg,fuel j)) (fun j => (r (f j)).val)
      (fun j => (r (f j)).time) := by
  let v : J ⊕ I → I := Sum.elim f id
  let a : J ⊕ I → ℕ := Sum.elim fuel (fun i => (r i).height + 1)
  have g (t : J ⊕ I) : (r (v t)).height < a t := by
    cases t with
    | inl j => exact h j
    | inr i => exact Nat.lt_succ_self _
  exact ((s.pull v).close blank (fun _ ⟨i,e⟩ => ⟨.inr i,e⟩) a g).pull Sum.inl

theorem System.atPort (s : System F z (Set.range r) r)
    (blank : Fixed F (fun _ : X => z))
    (a : Port F A X) (b : Port F B Y) {J : Type*} (u : J → Request A B)
    (f : J → I) (eq : ∀ j, r (f j) = a.move b (u j)) (fuel : J → ℕ)
    (h : ∀ j, (u j).height < fuel j) (t : Budget fun j => (u j).time) :
    Paid F (fun j => ((u j).arg,fuel j)) (fun j => (u j).val)
      (fun j => (u j).time) := by
  have p := s.atRoots blank f fuel (fun j => by rw [eq]; exact h _)
  rw [show (fun j => ((r (f j)).arg,fuel j)) = (fun j => (a.put (u j).arg,fuel j)) by
        funext j;rw [eq];rfl,
      show (fun j => (r (f j)).val) = (fun j => b.put (u j).val) by funext j;rw [eq];rfl,
      show (fun j => (r (f j)).time) = (fun j => (u j).time) by funext j;rw [eq];rfl] at p
  have x := Fixed.var (F:=F) (X:=A × ℕ)
  exact ((((x.fst.seq a.send).pair x.snd).paid _ t).seq p).seq (b.input _ t)

end NR53.Branch
