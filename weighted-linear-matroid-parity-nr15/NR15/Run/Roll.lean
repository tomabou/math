import NR15.Run.Ship

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

variable {ok : S → Prop} {pad : Mem X}

variable {d : Mem S} {f : X → Bool}
def Executes (r : Work S X) (f : X → Bool) : Row (Input S X) X :=
  fun a z t =>
    let B := a.1.1
    let n := a.1.2.1
    1 ≤ t ∧ (n:ℝ) ≤ t ∧ f a.2.2 = true ∧ 0 < B ∧
    ∃ xs m K ρ, 0 ≤ K ∧ Network r K ρ B a.2.1 n xs ∧
      Finish f B m xs z ∧ m+1 ≤ a.1.2.2 ∧
      ((m:ℝ)+1)*(n*K+reserve B ρ) + n*reserve B ρ + 1 ≤ t

theorem pay_network (h : Bill F r) (u : Fixed F f) : Bill F (Executes r f) := by
  apply Bill.uniform
  intro I a b T l
  have o : Budget T := fun i => (l i).1
  have v (i : I) : ∃ arr, Delivers check (move r) (Tag f)
      (launch (a i)) arr (T i) ∧ arr 0 = b i := by
    obtain ⟨_,_,i₀,q,_,_,_,_,k,g,p,t,y⟩ := l i
    obtain ⟨arr,⟨L,K,A,y₀,P,z,t',e⟩,eq⟩ := g.ship q k p i₀ t y
    refine ⟨arr,⟨L,K,A,y₀,change ?_ P,z,t',e⟩,eq⟩
    intro j le
    exact (tab_in _ _ le).symm
  choose arr p m using v
  have w : Fixed F (Tag f) := (Fixed.var.get (.num 0)).seq u
  have y := paid_launch (a:=a) (F:=F) o fun i => (l i).2.1
  have z := y.seq ((Pipe.paid (machine h) w).paid p)
  exact (paid_read z ((Fixed.num 0).paid a o) o).congr m

end Flow

end NR15.Run
