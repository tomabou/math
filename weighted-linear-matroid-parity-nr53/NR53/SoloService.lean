import NR53.HIShortest
import NR53.RouteVisit

/-! O.1, the single exchange version. At the crossing step the last
answer is returned without forming the next chart. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {b u v : Answer} {f : Service F} {y : Fragment}
variable [DecidableEq F] {s : ℝ} {W : Input F → ℝ}
  {I : Type*} {Z : I → ℝ}

theorem one_size (d : ℕ) : size 1 d = 1 :=
  le_antisymm (size_le Nat.zero_lt_one d) (size_pos _ _)

def singleResult (a : State F) (t : ℕ × Answer) : Fragment :=
  if a.1.rows < t.1 then (0,0,a.2) else (t.1,1,t.2)

def unitService (g : First F) : Service F where
  capacity _ := 1
  pos _ := Nat.zero_lt_one
  run a := singleResult a (g.run a)
  gives x b p v := by
    have h := g.ok (x,b) v p
    unfold singleResult
    split
    · exact Or.inl ⟨rfl,rfl,h.complete v le_rfl ‹_›⟩
    · rename_i e
      obtain ⟨w,t⟩ := h.hit (le_of_not_gt e)
      have l := h.lower
      rw [← t] at l
      right
      refine ⟨?_,Or.inl (by dsimp;rw [one_size];decide)⟩
      change Window _ _ _ _ _ (g.run (x,b)).1 1
      rw [← t]
      exact Window.single v w l

theorem fixed_singleResult : Fixed F (fun a : State F × ℕ × Answer => singleResult a.1 a.2) := by
  have w := Fixed.var (F := F) (X := State F × ℕ × Answer)
  have y := w.snd
  exact Fixed.by_test (w.fst.fst.fst.fst.lt y.fst)
    ((Fixed.num 0).pair ((Fixed.num 0).pair w.fst.snd))
    (y.fst.pair ((Fixed.num 1).pair y.snd))

def oneRate (s : ℝ) (x : Input F) := Greedy.rate s x + HI.runTime x

theorem unit_charged (F : Type) [Field F] [DecidableEq F] {δ : ℝ} (hδ : 0 < δ) :
    Charged (2+δ) (oneRate (2+δ)) (unitService (HI.first F)) := by
  have M := square_product F δ hδ
  rw [show (9:ℝ)/4+δ=2+δ+1/4 by ring] at M
  refine ⟨M,thin_product F δ hδ,by linarith,fun x _ => le_add_of_nonneg_right
    (Nat.cast_nonneg _),?_⟩
  let g := HI.first F
  let v := fun i : Entry F => i.val
  let T := fun i : Entry F => price 1 (oneRate (2+δ)) i.val ((unitService g).run i.val)
  have le (i) : HI.runTime (v i).1 ≤ T i := by
    unfold T price
    rw [one_size,Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left (by unfold Greedy.rate wideTime;positivity)
  have h : Budget T := fun i => (HI.load_bound v).budget i |>.trans (le i)
  have c := (HI.paid_first v (fun i => i.property.1) (fun i => i.property.2)).mono le
  exact (Paid.input.fst.pair c).thenFixed fixed_singleResult h

end Route
end NR53.Ordinary
