import NR15.Run.Stationary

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

variable {q : Tick S X Y} {pr : Print S X Y} {ds : List Y}

variable {f : X → Bool} {need : S → Bool} {blank : X} {nilY : Y}

variable {p₀ : Act S X}

variable {cmd : Command S X Y} {env : Setting S X Y} {d₀ : Mem S}
  {tag : X → Bool}

theorem Network.take (g : Network r K ρ B d₀ n xs) (j : ℕ) :
    Network r K ρ B d₀ n (xs.take j) := by
  induction g generalizing j with
  | zero => simp; exact .zero
  | step g z o w ih =>
    obtain ⟨i,u,_,a,_⟩ := w.take j
    exact .step (ih i) z o a

def delivery (cmd : Command S X Y) (pr : Print S X Y) (need : S → Bool) (f : X → Bool)
    (nilY : Y) := settle (delay cmd need f nilY) (release pr)

inductive Route (cmd : Command S X Y) (pr : Print S X Y) (need : S → Bool) (f : X → Bool)
    (blank : X) (nilY : Y) (K ρ : ℝ) (B : ℕ) (d : Mem S) :
    ℕ → List X → ℕ → Prop
  | empty : Route cmd pr need f blank nilY K ρ B d 0 [] 0
  | stage {p : Act S X} {e : Setting S X Y} {n c j : ℕ} {xs ys : List X} {u : S} :
      Route cmd pr need f blank nilY K ρ B d n xs c →
      Engine p cmd pr need f blank nilY e n B K ρ → e.ok (d n) →
      Play p f (d n) xs ys u j →
      Route cmd pr need f blank nilY K ρ B d (n+1) ys (c+j)

def starting (d : Mem S) (i : ℕ) := (d i,0)

theorem Route.network (h : Route cmd pr need f blank nilY K ρ B d₀ n xs i) :
    ∃ l, Network (delivery cmd pr need f nilY) K ρ B (starting d₀) n l ∧
      l.filter f = xs ∧ l.length ≤ i := by
  induction h with
  | empty => exact ⟨[],.zero,rfl,le_rfl⟩
  | stage _ g o p ih =>
    obtain ⟨l,t,y,z⟩ := ih
    obtain ⟨i,h,w,e,k,v⟩ := p.expand g.none.1 l y
    refine ⟨_,.step (t.take i) g.station.safe ⟨o,Nat.zero_le _⟩ e,k,?_⟩
    omega

theorem pay_delivery (h : Bill F cmd) (k : Fixed F need) (z : Fixed F f)
    (w : Fixed F (fun _ : S => nilY)) (g : Bill F pr) :
    Bill F (delivery cmd pr need f nilY) :=
  pay_settle (pay_delay h k z w) (pay_release g) (fun _ => _) (Fixed.var.fst.seq w)

theorem repeat_out (h : p₀ u none z u 0) (m : ℕ) :
    Tape (Delayed p₀ f blank) (u,0) [] (List.replicate m z) (u,0) := by
  induction m with
  | zero => exact .done _
  | succ m ih =>
    rw [List.replicate_succ]
    exact .spin (.exec h (by simp)) ih

theorem ceil_packet (h : 0 < B) (i : ℕ) :
    ∃ m, i ≤ m*B ∧ m*B < i+B ∧ ∀ j < m, j*B < i := by
  have p : ∃ m, i ≤ m*B := ⟨i,Nat.le_mul_of_pos_right i h⟩
  refine ⟨Nat.find p,Nat.find_spec p,?_,fun j q => Nat.lt_of_not_ge (Nat.find_min p q)⟩
  cases e : Nat.find p with
  | zero => simp; omega
  | succ a =>
    have k : a * B < i := Nat.lt_of_not_ge (Nat.find_min p (show a < Nat.find p by omega))
    rw [Nat.succ_mul];omega

end Flow

end NR15.Run
