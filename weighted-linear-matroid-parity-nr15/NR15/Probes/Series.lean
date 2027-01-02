import NR15.Probes.Outcome

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
variable {C : Columns F} {vecs : Mem (Vector F)} {o : Atlas R V A} {ledger : Log F}
local notation "sys₀" => net sens core d slack u B K ρ
variable {t : Test} {xs ys : Schedule} {root : ℕ} {ys₀ : Y} {f : Caps → ℕ}


theorem series (b : Behavior chan box) (h : Table D G C vecs)
    (t : Trials R G C xs) (z : box.Ok p y) (d : M.Desk root [] p r)
    (g : Agreed D G C p) (l : Known vecs (box.log y)) :
    ResultAt D chan box p y r G C vecs xs := by
  induction xs generalizing p y root r with
  | nil =>
    obtain ⟨u₀,path,s⟩ := (b.passive z).exit d
    exact ⟨p,u₀,.none,_,_,0,.refl p,.stop s,List.prefix_refl _,path,
      fun _ _ _ _ => by rw [Nat.zero_mul];exact Nat.zero_le _⟩
  | cons a xs ih =>
    have x := t a List.mem_cons_self
    have y₀ := h.ask g x l
    obtain ⟨u₀,path,d₀⟩ := (b.passive z).begin d (a.1+1)
    rcases b.compare z y₀ d₀ with ⟨o,y₁,r₁,i,m,v,e,d₁,z₁,l₁,m₁⟩|⟨q,y₁,r₁,i,m,v,e,s⟩
    · have l₂ : Known vecs (box.log y₁) := by
        rw [l₁];exact (l.more _ _).more _ _
      obtain ⟨q,r₂,opt,w,y₂,k,f,u,c,run,limit⟩ := ih
        (fun u x => t u (List.mem_cons_of_mem _ x)) z₁ d₁ (g.later v.next) l₂
      have miss : lost R V A C a :=
        ((y₀.one.agree.later v.next).as e).miss (y₀.two.agree.later v.next)
      have out := b.laws.add (b.laws.add path m) run
      rw [Nat.zero_add] at out
      refine ⟨q,r₂,opt,_,y₂,i+k,v.next.trans f,.skip miss u,?_,out,limit.skip x l₁ m₁ f⟩
      obtain ⟨tail,c⟩ := c
      exact ⟨tail,by simp only [List.cons_append,
        List.nil_append,tests,c]⟩
    have out := b.laws.add path m
    rw [Nat.zero_add] at out
    exact ⟨q,r₁,some a,_,y₁,i,v,.win e,⟨tests D vecs xs,rfl⟩,out,limit_win x s⟩

end Wire
end NR15.WP
