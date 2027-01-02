import NR15.Bisect.Tree

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bisect

open NR53 NR53.Branch NR15.Run
open scoped Classical
variable {F X Y : Type} [Field F] [DecidableEq F] {b : X → Bool} {fst : X → X}
 {p : Row X Y} {q : Row (X × Y) X} {r : Row ((X × Y) × Y) Y}
 {x : X} {y y' : Y} {d u : ℕ} {t : ℝ} {ι : Type*} {a : ι → Request X Y}


structure Program (F : Type) [Field F] [DecidableEq F] (b : X → Bool) (fst : X → X)
    (p : Row X Y) (q : Row (X × Y) X) (r : Row ((X × Y) × Y) Y) : Prop where
  blank : ∃ z : Y, Fixed F (fun _ : X => z)
  test : Fixed F b
  first : Fixed F fst
  small : Bill F p
  second : Bill F q
  last : Bill F r

variable (h : Program F b fst p q r)
include h

theorem Program.tree (z : Y) (u : ∀ i, Tree b fst p q r (a i)) :
    NR53.Branch.System F z (Tree b fst p q r) a := by
  apply NR53.Branch.System.test (p:=fun i => b (a i).arg = true) h.test (by simp)
  · exact NR53.Branch.System.zero (fee:=fun i => (a i.val).time)
      (fun i => ((u _).base i.property).1) (fun _ => le_rfl)
      (h.small.paid (fun i => ((u _).base i.property).2))
  · let J := {i // b (a i).arg ≠ true}
    choose l v w m using fun i : J => (u _).opened i.property
    refine NR53.Branch.System.two (fee:=w) (fun i => (m i).1) l v
      (fun i => (m i).2.2.1) (fun i => (m i).2.2.2.1)
      (fun i => (m i).2.2.2.2.1) ?_ (h.second.paid fun i => (m i).2.2.2.2.2.1)
      (h.last.paid fun i => (m i).2.2.2.2.2.2)
    exact (h.first.paid _ (fun i => (m i).1)).congr (fun i => (m i).2.1)

def Output (b : X → Bool) (fst : X → X) (p : Row X Y)
    (q : Row (X × Y) X) (r : Row ((X × Y) × Y) Y) : Row (X × ℕ) Y :=
  fun x y t => ∃ d, d < x.2 ∧ Tree b fst p q r ⟨x.1,y,d,t⟩

theorem Program.bill : Bill F (Output b fst p q r) := by
  apply Bill.uniform
  intro I x y T w
  choose d e u using w
  let J := {s : Request X Y // Tree b fst p q r s}
  let g := fun j : J => j.val
  obtain ⟨z,l⟩ := h.blank
  have p₀ := (h.tree (a:=g) z fun j => j.property).weaken
    (Q:=Set.range g) (fun a v => ⟨⟨a,v⟩,rfl⟩)
  let f : I → J := fun i => ⟨_,u i⟩
  exact p₀.atRoots l f (fun i => (x i).2) e


end NR15.Bisect
