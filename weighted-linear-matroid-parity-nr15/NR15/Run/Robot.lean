import NR15.Run.Stack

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

variable {port : Port Z X} {r₀ r₁ r₂ : Z}
  {ans : Z → X → Prop}

namespace Robot
variable {d : Robot F S X Y} {R : S → Prop} {e : ℕ} {L₀ : ℝ}
  {stack after : List Y} {act₀ : Y} {snd : X}

def setting (R : S → Prop) (e B : ℕ) (L : ℝ) :
    Setting (Session S Y) X X :=
  ⟨fun v => R v.1,fun _ => 0,fun _ => True,id,L,B,e⟩

def action (d : Robot F S X Y) (R : S → Prop) (e B : ℕ) (L : ℝ) :=
  d.gear.step (setting R e B L) d.idle

structure Valid (d : Robot F S X Y) (R : S → Prop) (e : ℕ) (L ρ : ℝ) : Prop where
  start : ∀ x : S × X, R x.1 →
    let m := d.enter x
    R m.1.1.1 ∧ m.1.2 ≤ e ∧ (d.use x:ℝ)+1 ≤ L + m.1.2*ρ
  inner : ∀ x : Inside S Y, R x.1.1 →
    let m := d.tick x
    R m.1.1.1 ∧ m.1.2 ≤ e ∧ (d.price x:ℝ)+1 ≤ L + (m.1.2+1)*ρ

theorem Valid.sound (h : d.Valid R e L₀ ρ) (q : 0 < n)
    (b : 0 < B) (z : 0 ≤ ρ) (y : f d.idle = false) (w : 1 ≤ L₀)
    (k : (e:ℝ)*ρ+B*L₀+B ≤ K) :
    d.gear.Sound (setting R e B L₀) f d.idle d.idle n B K ρ := by
  have m : (1:ℝ) ≤ B := by exact_mod_cast b
  refine ⟨b,(le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) z) (mul_nonneg (Nat.cast_nonneg _) (by linarith)))).trans k,
    z,m,⟨y,trivial,rfl,by simpa [setting]⟩,fun _ _ => le_rfl,k,
    fun t => (q.ne' t).elim,?_,?_⟩
  · intro a t x
    by_cases j : wants a = true
    · obtain ⟨i,p,g⟩ := h.start (a.1,x) t
      refine ⟨by simpa [gear,update,ready,j,setting,readIn] using i,
        by simpa [gear,update,ready,j,setting,readIn] using p,trivial,?_⟩
      simpa [gear,time,update,ready,j,setting,readIn,pull] using g
    obtain ⟨i,p,g⟩ := h.inner (d.readOwn (a,x)) t
    refine ⟨by simpa [gear,update,ready,j,setting] using i,
      by simpa [gear,update,ready,j,setting] using p,trivial,?_⟩
    simpa [gear,time,update,ready,j,setting,pull] using g
  intro s _ l _ x t h
  change (B:ℝ) + load (fun _ => 0) l ≤ t at h
  have u : (B:ℝ) ≤ t := by simpa [load] using h
  exact display _ _ (m.trans u) u x

def loc (d : Robot F S X Y) (s : S) (l : List Y) : Session S Y :=
  (s,Stack.repr d.eof l)

theorem take (h : d.enter (s,x) = ((d.loc u stack,j),snd)) :
    d.action R e B L₀ (d.loc s []) (some x) snd (d.loc u stack) j :=
  ⟨rfl,snd,by simpa only [gear,update,ready,loc,Stack.repr,wants,Stack.ready_nil,
    ite_true,readIn,Option.getD_some] using h,rfl⟩

theorem pulse (h : d.tick (d.loc s stack,act₀) = ((d.loc u after,j),snd)) :
    d.action R e B L₀ (d.loc s (act₀::stack)) none snd (d.loc u after) j :=
  ⟨rfl,snd,by simpa only [gear,update,ready,loc,Stack.repr,wants,Stack.ready_put,
    Bool.false_eq_true,ite_false,readOwn,Stack.remove,Stack.get_put] using h,rfl⟩
end Robot

end Flow

end NR15.Run
